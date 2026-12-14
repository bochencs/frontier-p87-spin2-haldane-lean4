import P87.Local

namespace P87
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

lemma row_action (num : Fin 17) (row : Quad) (hr : row ∈ (block num).toFinset) (vec : Four) :
    (volume row : ℂ) * (280 * (280 * openH (openH vec) (unpack row)) -
      175 * (280 * openH vec (unpack row)) + 140 * (280 * bond 1 2 vec (unpack row))) =
    ∑ col ∈ (block num).toFinset, (square (block num) row col : ℂ) * vec (unpack col) := by
  rw [action num row hr, action num row hr, middle_action num row hr, mul_sum]
  have expand (mid : Quad) (hm : mid ∈ (block num).toFinset) :
      280 * ((kernel row mid : ℂ) * openH vec (unpack mid)) =
      ∑ col ∈ (block num).toFinset, (kernel row mid : ℂ) * kernel mid col * vec (unpack col) := by
    rw [mul_left_comm, action num mid hm, mul_sum]
    simp only [mul_assoc]
  rw [sum_congr rfl expand, sum_comm, mul_sum, ← sum_sub_distrib, mul_sum,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro col _
  rw [square_eq num]
  push_cast
  rw [mul_assoc, add_mul, sub_mul, sum_mul]
  ring

def cost (vec : Four) (row : Quad) := ((weight (unpack row) : ℂ) * conj (vec (unpack row)) *
    (280 * (280 * openH (openH vec) (unpack row)) - 175 * (280 * openH vec (unpack row)) +
      140 * (280 * bond 1 2 vec (unpack row)))).re

lemma sector_bound (num : Fin 17) (ok : certify num = true) (vec : Four) :
    0 ≤ ∑ row ∈ (block num).toFinset, cost vec row := by
  have psd := sound _ _ 1 (unique_block num) (by decide) (show check (square (block num)) 1
    (block num) = true from ok)
  apply le_trans (add_nonneg (psd fun row => (vec (unpack row)).re)
    (psd fun row => (vec (unpack row)).im))
  unfold quad
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro row hr
  have wt : (weight (unpack row) : ℂ) = volume row := by
    simp only [weight, Fin.prod_univ_succ, volume, mult, Nat.cast_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, Finset.univ_eq_empty, prod_empty, mul_one, ← mul_assoc]
    rfl
  unfold cost
  rw [wt, mul_comm _ (conj _), mul_assoc, row_action num row hr, mul_sum, Complex.re_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro col _
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem open_bound (ok : ∀ num : Fin 17, certify num = true) (vec : Four) :
    5 * (dot vec (openH vec)).re ≤ 8 * (dot vec (openH (openH vec))).re +
      4 * (dot vec (bond 1 2 vec)).re := by
  have nn : 0 ≤ ∑ row, cost vec row := by
    let key (row : Quad) : Fin 17 := ⟨grade row, by unfold grade; omega⟩
    rw [← sum_fiberwise univ key]
    apply sum_nonneg
    intro num _
    have eq : univ.filter (fun row => key row = num) = (block num).toFinset := by
      ext row; simp only [mem_filter, mem_univ, true_and, mem_block, Fin.ext_iff, key]
    rw [eq]
    exact sector_bound num (ok num) vec
  have eq : (∑ row, cost vec row) =
      (280 * (280 * dot vec (openH (openH vec))) - 175 * (280 * dot vec (openH vec)) +
        140 * (280 * dot vec (bond 1 2 vec))).re := by
    unfold dot
    rw [← Equiv.sum_comp unpack, ← Equiv.sum_comp unpack, ← Equiv.sum_comp unpack]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Complex.re_sum]
    apply sum_congr rfl
    intro row _
    unfold cost
    congr 1
    ring
  rw [eq] at nn
  norm_num [Complex.mul_re] at nn
  linarith
end
end P87
