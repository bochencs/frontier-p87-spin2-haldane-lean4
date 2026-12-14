import P87.Model
import P87.Sound

namespace P87
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
abbrev Four := State (Fin 4)
def unpack : Quad ≃ Config (Fin 4) where
  toFun row := ![row.1, row.2.1, row.2.2.1, row.2.2.2]
  invFun cfg := (cfg 0, cfg 1, cfg 2, cfg 3)
  left_inv _ := rfl
  right_inv cfg := by funext idx; fin_cases idx <;> rfl

def openH (vec : Four) := bond 0 1 vec + bond 1 2 vec + bond 2 3 vec

lemma rate_eq (out inp : Two) : 280 * (entry out inp : ℂ) =
    if charge inp = charge out then (rate (inp 0) (inp 1) : ℂ) else 0 := by
  have fact : ∀ left right : Spin, (280 : ℚ) *
      ((↑(mult left * mult right) : ℚ) / Nat.choose 8 (left.val + right.val)) =
        rate left right := by decide +kernel
  unfold entry
  split
  · rename_i eq
    rw [← eq]
    have cast := congrArg (Rat.cast : ℚ → ℂ) (fact (inp 0) (inp 1))
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast] at cast
    exact cast
  simp

lemma middle_action (num : Fin 17) (row : Quad) (hr : row ∈ (block num).toFinset) (vec : Four) :
    280 * bond 1 2 vec (unpack row) =
      ∑ col ∈ (block num).toFinset, (middle row col : ℂ) * vec (unpack col) := by
  have level := (mem_block row num).mp hr
  have fiber : (block num).toFinset = univ.filter (fun col => grade col = num.val) := by
    ext col; simp only [mem_block, mem_filter, mem_univ, true_and]
  rw [fiber, sum_filter]
  simp only [bond, mul_sum, ← mul_assoc, rate_eq, middle]
  rcases row with ⟨first, second, third, last⟩
  unfold grade at level
  apply Fintype.sum_of_injective (fun inp : Two => (first, inp 0, inp 1, last))
  · intro src tgt eq; simp at eq; funext idx; fin_cases idx
    · exact eq.1
    · exact eq.2
  · rintro ⟨other, left, right, final⟩ miss
    have ne : ¬ (first = other ∧ last = final) := by
      rintro ⟨rfl,rfl⟩; exact miss ⟨![left,right], rfl⟩
    simp [ne]
  intro inp
  have update : put 1 2 (unpack (first, second, third, last)) inp =
      unpack (first, inp 0, inp 1, last) := by funext idx; fin_cases idx <;> rfl
  rw [update]
  simp [charge, readPair, grade, ← level, ite_mul, add_assoc]
  rw [← add_assoc, ← add_assoc second.val]
  simp; rfl

lemma action (num : Fin 17) (row : Quad) (hr : row ∈ (block num).toFinset) (vec : Four) :
    280 * openH vec (unpack row) =
      ∑ col ∈ (block num).toFinset, (kernel row col : ℂ) * vec (unpack col) := by
  have level := (mem_block row num).mp hr
  have fiber : (block num).toFinset = univ.filter (fun col => grade col = num.val) := by
    ext col; simp only [mem_block, mem_filter, mem_univ, true_and]
  have mid := middle_action num row hr vec
  rw [fiber, sum_filter] at mid ⊢
  simp only [openH, Pi.add_apply, bond, mul_add, mul_sum, ← mul_assoc, rate_eq, kernel,
    Int.cast_add, add_mul, ite_add_zero, sum_add_distrib]
  rcases row with ⟨first, second, third, last⟩
  unfold grade at level
  have two_ext {src tgt : Two} (ha : src 0 = tgt 0) (hb : src 1 = tgt 1) : src = tgt := by
    funext idx; fin_cases idx <;> assumption
  congr 1
  · congr 1
    · apply Fintype.sum_of_injective (fun inp : Two => (inp 0, inp 1, third, last))
      · intro src tgt eq; simp at eq; exact two_ext eq.1 eq.2
      · rintro ⟨left, right, other, final⟩ miss
        have ne : (third, last) ≠ (other, final) := fun eq =>
          miss ⟨![left,right], congrArg (fun pair => (left,right,pair)) eq⟩
        simp [ne]
      intro inp
      have update : put 0 1 (unpack (first, second, third, last)) inp =
          unpack (inp 0, inp 1, third, last) := by funext idx; fin_cases idx <;> rfl
      rw [update]
      simp [charge, readPair, grade, ← level, ite_mul]; rfl
    · simpa only [bond, mul_sum, ← mul_assoc, rate_eq] using mid
  · apply Fintype.sum_of_injective (fun inp : Two => (first, second, inp 0, inp 1))
    · intro src tgt eq; simp at eq; exact two_ext eq.1 eq.2
    · rintro ⟨other, final, left, right⟩ miss
      have ne : ¬ (first = other ∧ second = final) := by
        rintro ⟨rfl,rfl⟩; exact miss ⟨![left,right], rfl⟩
      simp [ne]
    intro inp
    have update : put 2 3 (unpack (first, second, third, last)) inp =
        unpack (first, second, inp 0, inp 1) := by funext idx; fin_cases idx <;> rfl
    rw [update]
    simp [charge, readPair, grade, ← level, ite_mul, add_assoc]; rfl
end
end P87
