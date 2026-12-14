import P87.Energy

namespace P87
noncomputable section
open Finset
set_option maxHeartbeats 2000000
variable {L : ℕ} [NeZero L]

def witness (pair : ℕ → ℕ → ℝ) : ℝ :=
  3 * (pair 0 0 + pair 1 1 + pair 2 2) + 4 * pair 1 1 + 16 * (pair 0 1 + pair 1 2 + pair 0 2)

def corr (pair : ZMod L → ZMod L → ℝ) (dist : ZMod L) := ∑ pos, pair pos (pos + dist)

theorem translated (pair : ZMod L → ZMod L → ℝ) :
    (∑ pos : ZMod L, witness (fun left right => pair (pos + left) (pos + right))) =
    13 * corr pair 0 + 32 * corr pair 1 + 16 * corr pair 2 := by
  have shift (left right : ZMod L) :
      (∑ pos, pair (pos + left) (pos + right)) = corr pair (right - left) := by
    simpa [corr, add_assoc] using Equiv.sum_comp (Equiv.addRight left)
      (fun pos => pair pos (pos + (right - left)))
  simp only [witness, sum_add_distrib, ← mul_sum, shift]
  norm_num
  ring

def coeff (dist : ℕ) : ℝ := if dist = 1 then 2 else if dist = 2 then 1 else 0

theorem transfer (len : 9 ≤ L) (pair : ZMod L → ZMod L → ℝ)
    (sym : ∀ left right, pair left right = pair right left)
    (far : ∀ pos dist : ZMod L, dist ≠ 0 → dist ≠ 1 → dist ≠ -1 → 0 ≤ pair pos (pos + dist))
    (localQ : ∀ pos : ZMod L, 0 ≤ witness (fun left right => pair (pos + left) (pos + right))) :
    3 / 16 * (∑ pos, pair pos pos) ≤ ∑ pos, ∑ other, pair pos other := by
  let energy := corr pair
  have rev (dist : ZMod L) : energy (-dist) = energy dist := by
    exact (Equiv.sum_comp (Equiv.addRight dist) (fun pos => pair pos (pos + -dist))).symm.trans
        (show (∑ pos : ZMod L, pair (pos + dist) (pos + dist + -dist)) = energy dist by
          simp only [energy, corr, add_neg_cancel_right]; exact sum_congr rfl fun pos _ => sym _ _)
  have lower (dist : ZMod L) :
      (coeff dist.val + coeff (-dist).val) * energy dist ≤
      if dist = 0 then 0 else 2 * energy dist := by
    by_cases zero : dist = 0
    · simp [zero, coeff]
    rw [ite_eq_right zero]
    let : NeZero dist := ⟨zero⟩
    have small : (1 : ZMod L).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega))
    by_cases near : dist = 1 ∨ dist = -1
    · have one : (1 : ZMod L) ≠ 0 := fun bad => by rw [bad, ZMod.val_zero] at small; omega
      let : NeZero (1 : ZMod L) := ⟨one⟩
      rcases near with rfl | rfl <;> simp [coeff, ZMod.val_neg_of_ne_zero, small,
        show L - 1 ≠ 1 by omega, show L - 1 ≠ 2 by omega]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun pos _ => far pos dist zero
      (not_or.mp near).1 (not_or.mp near).2)
    rw [ZMod.val_neg_of_ne_zero]
    have := dist.val_lt
    unfold coeff
    split_ifs <;> first | omega | norm_num
  have bound := sum_le_sum (s := univ) fun dist _ => lower dist
  have reflected : (∑ dist : ZMod L, coeff (-dist).val * energy dist) =
      ∑ dist : ZMod L, coeff dist.val * energy dist := by
    simpa [rev] using Equiv.sum_comp (Equiv.neg (ZMod L)) (fun dist => coeff dist.val * energy dist)
  have total : (∑ dist, energy dist) = ∑ pos, ∑ other, pair pos other := by
    unfold energy corr
    rw [sum_comm]
    exact sum_congr rfl fun pos _ => Equiv.sum_comp (Equiv.addLeft pos) (pair pos)
  have weighted : (∑ dist : ZMod L, coeff dist.val * energy dist) =
      2 * energy 1 + energy 2 := by
    have point (dist : ZMod L) : coeff dist.val * energy dist =
        ∑ idx ∈ range 3, if (idx : ZMod L) = dist then coeff idx * energy idx else 0 := by
      by_cases inside : dist.val < 3
      · rw [sum_eq_single_of_mem dist.val (mem_range.mpr inside)]
        · simp
        intro idx hi ne
        rw [ite_eq_right]
        intro eq
        exact ne ((ZMod.val_natCast_of_lt (n := L) (a := idx) (by simp at hi; omega)).symm.trans
          (congrArg ZMod.val eq))
      rw [sum_eq_zero]
      · simp [coeff, show dist.val ≠ 1 by omega, show dist.val ≠ 2 by omega]
      intro idx hi
      rw [ite_eq_right]
      intro eq
      simp at hi
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (by omega)] at this
      omega
    simp_rw [point]
    rw [sum_comm]
    norm_num [sum_range_succ, coeff]
  have splitZero (dist : ZMod L) : (if dist = 0 then 0 else 2 * energy dist) =
      2 * energy dist - if dist = 0 then 2 * energy dist else 0 := by split <;> simp
  simp only [add_mul, sum_add_distrib, reflected, weighted, splitZero,
    sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, total] at bound
  have positive := sum_nonneg (s := univ) fun pos _ => localQ pos
  rw [translated] at positive
  have diag : (∑ pos, pair pos pos) = energy 0 := by simp [energy, corr]
  rw [diag]
  unfold energy at *
  linarith


def site (idx : ℕ) : Fin 4 := ⟨idx % 4, Nat.mod_lt _ (by decide)⟩
def localBond (idx : ℕ) := bond (site idx) (site (idx + 1))
def FourPSD : Prop := ∀ vec : Four,
  0 ≤ witness (fun left right => (dot (localBond left vec) (localBond right vec)).re)

lemma local_positive (ok : ∀ num : Fin 17, certify num = true) : FourPSD := by
  intro vec
  have bound := open_bound ok vec
  have add (src left right : Four) : dot src (left + right) = dot src left + dot src right := by
    simp [dot, mul_add, sum_add_distrib]
  have adj (src tgt : Four) : dot src (openH tgt) = dot (openH src) tgt := by
    unfold openH
    rw [add, add, ← (projection (by decide : (0 : Fin 4) ≠ 1) src tgt).1,
      ← (projection (by decide : (1 : Fin 4) ≠ 2) src tgt).1,
      ← (projection (by decide : (2 : Fin 4) ≠ 3) src tgt).1]
    simp [dot, mul_add, add_mul, sum_add_distrib]
  have leftAdd (left right tgt : Four) : dot (left + right) tgt = dot left tgt + dot right tgt := by
    simp [dot, mul_add, add_mul, sum_add_distrib]
  have diag (left right : Fin 4) (ne : left ≠ right) :
      dot vec (bond left right vec) = dot (bond left right vec) (bond left right vec) := by
    rw [(projection ne vec _).1, (projection ne vec vec).2]
  have flip (src tgt : Four) : (dot src tgt).re = (dot tgt src).re := by
    rw [← dot_sym, Complex.conj_re]
  rw [adj vec (openH vec)] at bound
  simp only [openH, add, leftAdd, Complex.add_re] at bound
  rw [diag 0 1 (by decide), diag 1 2 (by decide), diag 2 3 (by decide),
    flip (bond 1 2 vec) (bond 0 1 vec), flip (bond 2 3 vec) (bond 0 1 vec),
    flip (bond 2 3 vec) (bond 1 2 vec)] at bound
  change 0 ≤ 3 * ((dot (bond 0 1 vec) (bond 0 1 vec)).re + (dot (bond 1 2 vec) (bond 1 2 vec)).re +
    (dot (bond 2 3 vec) (bond 2 3 vec)).re) + 4 * (dot (bond 1 2 vec) (bond 1 2 vec)).re +
    16 * ((dot (bond 0 1 vec) (bond 1 2 vec)).re +
    (dot (bond 1 2 vec) (bond 2 3 vec)).re + (dot (bond 0 1 vec) (bond 2 3 vec)).re)
  linarith

lemma witness_sum {Idx : Type} [Fintype Idx] (factor : Idx → ℝ) (kernel : Idx → ℕ → ℕ → ℝ) :
    witness (fun left right => ∑ idx, factor idx * kernel idx left right) =
    ∑ idx, factor idx * witness (kernel idx) := by
  simp only [witness, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro idx _
  ring

theorem lift_four (len : 9 ≤ L) (cert : FourPSD) (vec : State (ZMod L)) (pos : ZMod L) :
    0 ≤ witness (fun left right =>
      (dot (periodic (pos + (left : ZMod L)) vec) (periodic (pos + (right : ZMod L)) vec)).re) := by
  let inc (idx : Fin 4) := pos + (idx.val : ZMod L)
  have inj : Function.Injective inc := by
    intro first second eq
    have he := congrArg ZMod.val (add_left_cancel (show pos + (first.val : ZMod L) =
      pos + (second.val : ZMod L) from eq))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    exact Fin.ext he
  let embed := extendSites inc inj
  have act (idx : ℕ) (hi : idx < 3) (tail : Config (Outside inc)) :
      slice embed tail (periodic (pos + idx) vec) = localBond idx (slice embed tail vec) := by
    have atSite (num : ℕ) (hn : num < 4) : embed (.inl (site num)) = pos + num := by
      change pos + ((num % 4 : ℕ) : ZMod L) = _
      rw [Nat.mod_eq_of_lt hn]
    have he := slice_bond embed tail vec (site idx) (site (idx + 1))
    rw [atSite idx (by omega), atSite (idx+1) (by omega), Nat.cast_add, Nat.cast_one,
      ← add_assoc] at he
    exact he
  have splitRe (src tgt : State (ZMod L)) : (dot src tgt).re =
      ∑ tail, weight tail * (dot (slice embed tail src) (slice embed tail tgt)).re := by
    rw [split_dot embed]; simp [Complex.re_sum]
  let kernel := fun (tail : Config (Outside inc)) (left right : ℕ) =>
    (dot (localBond left (slice embed tail vec)) (localBond right (slice embed tail vec))).re
  have good : 0 ≤ ∑ tail, weight tail * witness (kernel tail) :=
    sum_nonneg fun tail _ => mul_nonneg (weight_pos tail).le (cert _)
  rw [← witness_sum] at good
  simp only [witness, splitRe, act 0 (by decide), act 1 (by decide), act 2 (by decide)]
  exact good

theorem ring_bound (cert : FourPSD) (len : 9 ≤ L) (vec : State (ZMod L)) :
    3 / 16 * (dot vec (hamiltonian vec)).re ≤
      (dot (hamiltonian vec) (hamiltonian vec)).re := by
  let pair := fun left right : ZMod L => (dot (periodic left vec) (periodic right vec)).re
  have sym (left right : ZMod L) : pair left right = pair right left := by
    unfold pair
    rw [← dot_sym, Complex.conj_re]
  have far (pos dist : ZMod L) (nz : dist ≠ 0) (np : dist ≠ 1) (nm : dist ≠ -1) :
      0 ≤ pair pos (pos + dist) := by
    apply far_pos (distinct len pos) (distinct len (pos + dist)) _ _ _ _ vec
    · simpa using nz
    · rw [add_assoc]; simpa [← eq_neg_iff_add_eq_zero] using nm
    · simpa using np.symm
    simpa using nz
  have expand (src : State (ZMod L)) : dot src (hamiltonian vec) =
      ∑ pos, dot src (periodic pos vec) := by
    simp only [hamiltonian, dot, Finset.sum_apply, mul_sum]; rw [sum_comm]
  rw [energy_identity len, expand]
  simp only [Complex.re_sum]
  have row (pos : ZMod L) : (dot (hamiltonian vec) (periodic pos vec)).re =
      ∑ other, pair pos other := by rw [← dot_sym, Complex.conj_re, expand, Complex.re_sum]
  simp_rw [row]
  exact transfer len pair sym far (lift_four len cert vec)

theorem spectral_gap (cert : FourPSD) (len : 9 ≤ L) (vec : State (ZMod L))
    (ne : vec ≠ 0) (ev : ℂ) (eigen : hamiltonian vec = ev • vec) :
    ev.im = 0 ∧ (ev = 0 ∨ 3 / 16 ≤ ev.re) := by
  have pos := dot_pos vec ne
  have realDot (src : State (ZMod L)) : (dot src src).im = 0 := by rw [dot_self]; simp
  have lin (src : State (ZMod L)) : dot src (ev • vec) = ev * dot src vec := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have realE : (dot vec (hamiltonian vec)).im = 0 := by
    rw [energy_identity len, Complex.im_sum]; simp [realDot]
  rw [eigen, lin, Complex.mul_im, realDot, mul_zero, zero_add] at realE
  have im := (mul_eq_zero.mp realE).resolve_right pos.ne'
  refine ⟨im, ?_⟩
  have bound := ring_bound cert len vec
  rw [eigen, lin, lin, ← dot_sym vec (ev • vec), lin] at bound
  simp only [Complex.mul_re, Complex.conj_re, im, zero_mul, sub_zero] at bound
  have nonneg : 0 ≤ (dot vec (hamiltonian vec)).re := by
    rw [energy_identity len, Complex.re_sum]; exact sum_nonneg fun _ _ => dot_nonneg _
  rw [eigen, lin, Complex.mul_re, im, zero_mul, sub_zero] at nonneg
  rcases nonneg.eq_or_lt with zero | positive
  · exact Or.inl (Complex.ext ((mul_eq_zero.mp zero.symm).resolve_right pos.ne') im)
  exact Or.inr (le_of_mul_le_mul_right bound positive)

theorem H_squared (cert : FourPSD) (len : 9 ≤ L) (vec : State (ZMod L)) :
    3 / 16 * (dot vec (hamiltonian vec)).re ≤
      (dot vec (hamiltonian (hamiltonian vec))).re := by
  rw [← H_adjoint len vec (hamiltonian vec)]
  exact ring_bound cert len vec

def GapAt (op : State (ZMod L) → State (ZMod L)) (e₀ gap : ℝ) : Prop :=
  (∃ vec, vec ≠ 0 ∧ op vec = (e₀ : ℂ) • vec) ∧
  ∃ e₁ : ℝ, e₀ < e₁ ∧ gap ≤ e₁ - e₀ ∧
    (∃ vec, vec ≠ 0 ∧ op vec = (e₁ : ℂ) • vec) ∧
    ∀ vec, vec ≠ 0 → ∀ ev : ℂ, op vec = ev • vec →
      ev.im = 0 ∧ (ev = (e₀ : ℂ) ∨ e₁ ≤ ev.re)

theorem constant_excitation :
    (1 : State (ZMod L)) ≠ 0 ∧ hamiltonian (1 : State (ZMod L)) = (L : ℂ) • (1 : State (ZMod L)) := by
  have fixed (pos : ZMod L) : periodic pos 1 = 1 := by
    funext cfg
    simp only [periodic, bond, Pi.one_apply, mul_one, ← Rat.cast_sum, mass_sum, Rat.cast_one]
  refine ⟨one_ne_zero, ?_⟩
  funext cfg
  simp [hamiltonian, fixed, ZMod.card]

theorem chain_gap (cert : FourPSD) (len : 9 ≤ L) :
    GapAt (hamiltonian (L := L)) 0 (3 / 16) := by
  let operator : Module.End ℂ (State (ZMod L)) := {
    toFun := hamiltonian
    map_add' := by
      intro src tgt
      funext cfg
      simp [hamiltonian, periodic, bond, mul_add, sum_add_distrib]
    map_smul' := by
      intro scalar vec
      funext cfg
      simp [hamiltonian, periodic, bond, mul_sum, mul_left_comm] }
  let excited := {ev : ℂ | 0 < ev.re ∧ ∃ vec : State (ZMod L),
    vec ≠ 0 ∧ hamiltonian vec = ev • vec}
  have finite : excited.Finite := by
    apply operator.finite_hasEigenvalue.subset
    rintro ev ⟨_, vec, ne, eq⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := vec)
      ⟨Module.End.mem_eigenspace_iff.mpr eq, ne⟩
  have nonempty : excited.Nonempty := by
    refine ⟨L, ?_, 1, constant_excitation⟩
    simpa using (show (0 : ℝ) < L by positivity)
  obtain ⟨first, ⟨pos, vec, ne, eq⟩, least⟩ := Set.exists_min_image excited Complex.re finite nonempty
  obtain ⟨realFirst, bound⟩ := spectral_gap cert len vec ne first eq
  have nz : first ≠ 0 := by intro zero; simp [zero] at pos
  refine ⟨by simpa using ground_exists len, first.re, pos, by simpa using bound.resolve_left nz,
    ⟨vec, ne, ?_⟩, ?_⟩
  · rwa [show (first.re : ℂ) = first from Complex.ext rfl realFirst.symm]
  intro other nonzero ev eigen
  obtain ⟨realEv, zero | lower⟩ := spectral_gap cert len other nonzero ev eigen
  · exact ⟨realEv, Or.inl (by simpa using zero)⟩
  exact ⟨realEv, Or.inr (least ev ⟨lt_of_lt_of_le (by norm_num) lower, other, nonzero, eigen⟩)⟩

theorem endpoint_of_four (cert : FourPSD) (len : 9 ≤ L) :
    GapAt (hamiltonian (L := L)) 0 (3 / 16) ∧
    (∀ vec : State (ZMod L), 3 / 16 * (dot vec (hamiltonian vec)).re ≤
      (dot vec (hamiltonian (hamiltonian vec))).re) :=
  ⟨chain_gap cert len, H_squared cert len⟩

#print axioms spectral_gap
#print axioms H_squared
#print axioms constant_excitation
#print axioms chain_gap
#print axioms endpoint_of_four
end
end P87
