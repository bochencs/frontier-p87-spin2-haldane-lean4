import P87.Natural

namespace P87

theorem decode {Idx : Type} (rows : List Idx) (mat : Idx → Idx → ℕ)
    (orig : Idx → Idx → ℤ) (prev : ℕ) (pos : 0 < prev)
    (rel : ∀ row ∈ rows, ∀ col ∈ rows,
      orig row col = (mat row col : ℤ) - ↑(4294967296 * prev : ℕ))
    (ok : biased mat prev rows = true) : check orig prev rows = true := by
  induction rows generalizing mat orig prev with
  | nil => rfl
  | cons idx tail ih =>
    simp only [List.forall_mem_cons] at rel
    rw [biased, Bool.and_eq_true] at ok
    rw [check, Bool.and_eq_true]
    constructor
    · simp only [List.all_eq_true, beq_iff_eq] at ok ⊢
      intro col mem
      rw [rel.1.2 col mem, (rel.2 col mem).1, ok.1 col mem]
    have step := ok.2
    split at step
    · rename_i zero
      rw [ite_eq_left (by rw [rel.1.1, zero, sub_self]), Bool.and_eq_true]
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at step ⊢
      exact ⟨fun col mem => by rw [rel.1.2 col mem, step.1 col mem, sub_self],
        ih mat orig prev pos (fun row mem => (rel.2 row mem).2) step.2⟩
    · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at step
      let offset := 4294967296 * prev
      let pivot := mat idx idx - offset
      let next := fun row col => (pivot * mat row col + offset * (mat row idx + mat idx col) -
        (mat row idx * mat idx col + offset * offset)) / prev
      have hp : 0 < pivot := Nat.sub_pos_of_lt step.1.1
      have pe : orig idx idx = (pivot : ℤ) := by
        rw [rel.1.1, show pivot = mat idx idx - offset from rfl, Nat.cast_sub step.1.1.le]
      have pp : 0 < orig idx idx := by rw [pe]; exact_mod_cast hp
      have eq (row) (hr : row ∈ tail) (col) (hc : col ∈ tail) :
          (orig idx idx * orig row col - orig row idx * orig idx col) / (prev : ℤ) =
            (next row col : ℤ) - ↑(4294967296 * pivot : ℕ) ∧
          (orig idx idx * orig row col - orig row idx * orig idx col) / (prev : ℤ) * prev =
            orig idx idx * orig row col - orig row idx * orig idx col := by
        have exactStep : next row col * prev + (mat row idx * mat idx col + offset * offset) =
            pivot * mat row col + offset * (mat row idx + mat idx col) := step.1.2 row hr col hc
        have cast := congrArg (Nat.cast : ℕ → ℤ) exactStep
        have ident : orig idx idx * orig row col - orig row idx * orig idx col =
            ((next row col : ℤ) - ↑(4294967296 * pivot : ℕ)) * prev := by
          rw [pe, (rel.2 row hr).2 col hc, (rel.2 row hr).1, rel.1.2 col hc]
          unfold offset at cast
          push_cast at cast ⊢
          linear_combination -cast
        rw [ident, Int.mul_ediv_cancel _ (by omega : (prev : ℤ) ≠ 0)]
        exact ⟨rfl, rfl⟩
      rw [ite_eq_right pp.ne']
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨pp, fun row hr col hc => (eq row hr col hc).2⟩, ?_⟩
      rw [pe]
      apply ih next _ pivot hp _ step.2
      intro row hr col hc
      simpa only [pe] using (eq row hr col hc).1

theorem certified (num : ℕ) (ok : runBlock num = true) : certify num = true := by
  simp only [runBlock, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  apply decode _ _ _ 1 (by decide) _ ok.2
  intro row hr col hc
  simp [Int.toNat_of_nonneg (ok.1 row hr col hc)]

end P87
