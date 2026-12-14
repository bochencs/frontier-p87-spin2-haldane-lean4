import P87.Checker

namespace P87
open Finset
noncomputable section
variable {Idx : Type} [DecidableEq Idx]

def quad (rows : Finset Idx) (mat : Idx → Idx → ℤ) (vec : Idx → ℝ) :=
  ∑ row ∈ rows, ∑ col ∈ rows, (mat row col : ℝ) * vec row * vec col

theorem sound (rows : List Idx) (mat : Idx → Idx → ℤ) (prev : ℤ)
    (uniq : rows.Nodup) (positive : 0 < prev) (ok : check mat prev rows = true)
    (vec : Idx → ℝ) : 0 ≤ quad rows.toFinset mat vec := by
  induction rows generalizing mat prev with
  | nil => simp [quad]
  | cons idx tail ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp uniq
    rw [check, Bool.and_eq_true, List.all_eq_true] at ok
    have symm (col) (mem : col ∈ tail.toFinset) : mat idx col = mat col idx :=
      eq_of_beq (ok.1 col (List.mem_toFinset.mp mem))
    let cross := ∑ col ∈ tail.toFinset, (mat idx col : ℝ) * vec col
    have expand : quad (idx :: tail).toFinset mat vec =
        mat idx idx * vec idx ^ 2 + 2 * vec idx * cross + quad tail.toFinset mat vec := by
      have out : idx ∉ tail.toFinset := by simpa using fresh
      have left : (∑ row ∈ tail.toFinset, (mat row idx : ℝ) * vec row * vec idx) =
          vec idx * cross := by
        unfold cross
        rw [mul_sum]
        exact sum_congr rfl fun row mem => by rw [symm row mem]; ring
      have right : (∑ col ∈ tail.toFinset, (mat idx col : ℝ) * vec idx * vec col) =
          vec idx * cross := by
        unfold cross
        rw [mul_sum]
        exact sum_congr rfl fun col _ => by ring
      simp only [quad, List.toFinset_cons, sum_insert out, sum_add_distrib, left, right]
      ring
    rw [expand]
    have step := ok.2
    split at step
    · rename_i zero
      rw [Bool.and_eq_true, List.all_eq_true] at step
      have van : cross = 0 := sum_eq_zero fun col mem => by
        rw [show mat idx col = 0 from eq_of_beq (step.1 col (List.mem_toFinset.mp mem))]
        simp
      simpa [zero, van] using ih mat prev nodup positive step.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at step
      let next := fun row col => (mat idx idx * mat row col - mat row idx * mat idx col) / prev
      have sub := ih next (mat idx idx) nodup step.1.1 step.2
      have iden : (prev : ℝ) * quad tail.toFinset next vec =
          (mat idx idx : ℝ) * quad tail.toFinset mat vec - cross ^ 2 := by
        unfold quad cross
        rw [sq, sum_mul_sum]
        simp only [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro row hr
        apply sum_congr rfl
        intro col hc
        have eq : next row col * prev = mat idx idx * mat row col - mat row idx * mat idx col :=
          step.1.2 row (List.mem_toFinset.mp hr) col (List.mem_toFinset.mp hc)
        have cast := congrArg (Int.cast : ℤ → ℝ) eq
        push_cast at cast
        rw [symm row hr]
        linear_combination vec row * vec col * cast
      have pos : (0 : ℝ) < mat idx idx := by exact_mod_cast step.1.1
      have nn := mul_nonneg (show (0 : ℝ) ≤ prev by exact_mod_cast positive.le) sub
      rw [iden] at nn
      apply nonneg_of_mul_nonneg_right _ pos
      nlinarith only [nn, sq_nonneg ((mat idx idx : ℝ) * vec idx + cross)]

theorem unique_block : ∀ num : Fin 17, (block num).Nodup := by decide +kernel

lemma mem_block (row : Quad) (num : ℕ) : row ∈ (block num).toFinset ↔ grade row = num := by
  rcases row with ⟨first, second, third, last⟩
  simp [block]

lemma square_eq (num : Fin 17) (row col : Quad) :
    square (block num) row col = (volume row : ℤ) *
      ((∑ mid ∈ (block num).toFinset, kernel row mid * kernel mid col) - 175 * kernel row col +
        140 * middle row col) := by
  unfold square
  rw [← List.sum_toFinset _ ((unique_block num).filter _)]
  congr 3
  apply sum_subset
  · intro mid mem
    simp at mem
    simpa using mem.1
  intro mid mem miss
  simp at mem miss
  rw [miss mem, zero_mul]
end
end P87
