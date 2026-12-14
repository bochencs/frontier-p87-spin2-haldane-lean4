import Mathlib

open Finset
noncomputable section
namespace P87
set_option maxHeartbeats 2000000

variable {L : ℕ} [NeZero L]
open scoped ComplexConjugate
open scoped Classical
abbrev Spin := Fin 5
abbrev Config (Site : Type) := Site → Spin
abbrev State (Site : Type) := Config Site → ℂ
variable {Site Block Rest : Type}

def weight [Fintype Site] (cfg : Config Site) : ℝ := ∏ idx, (Nat.choose 4 (cfg idx).val : ℝ)

lemma weight_pos [Fintype Site] (cfg : Config Site) : 0 < weight cfg := by
  apply prod_pos
  intro idx _
  exact_mod_cast Nat.choose_pos (show (cfg idx).val ≤ 4 by omega)

section
variable [DecidableEq Site] [DecidableEq Block] [DecidableEq Rest]
def dot [Fintype Site] (vec other : State Site) : ℂ :=
  ∑ cfg, (weight cfg : ℂ) * conj (vec cfg) * other cfg

lemma dot_sym [Fintype Site] (vec other : State Site) :
    conj (dot vec other) = dot other vec := by
  simp only [dot, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma dot_self [Fintype Site] (vec : State Site) :
    dot vec vec = ((∑ cfg, weight cfg * Complex.normSq (vec cfg) : ℝ) : ℂ) := by
  simp [dot, Complex.normSq_eq_conj_mul_self, mul_assoc]

lemma dot_nonneg [Fintype Site] (vec : State Site) : 0 ≤ (dot vec vec).re := by
  rw [dot_self, Complex.ofReal_re]
  exact sum_nonneg fun cfg _ => mul_nonneg (weight_pos cfg).le (Complex.normSq_nonneg _)

lemma dot_pos [Fintype Site] (vec : State Site) (ne : vec ≠ 0) : 0 < (dot vec vec).re := by
  rw [dot_self, Complex.ofReal_re]
  obtain ⟨cfg, hn⟩ := Function.ne_iff.mp ne
  exact sum_pos' (fun idx _ => mul_nonneg (weight_pos idx).le (Complex.normSq_nonneg _))
    ⟨cfg, mem_univ _, mul_pos (weight_pos _) (Complex.normSq_pos.mpr hn)⟩

def join (embed : Block ⊕ Rest ≃ Site) : Config Block × Config Rest ≃ Config Site :=
  (Equiv.sumArrowEquivProdArrow Block Rest Spin).symm.trans
    (embed.arrowCongr (Equiv.refl Spin))

def slice (embed : Block ⊕ Rest ≃ Site) (tail : Config Rest) (vec : State Site) : State Block :=
  fun cfg => vec (join embed (cfg, tail))

lemma split_dot [Fintype Site] [Fintype Block] [Fintype Rest]
    (embed : Block ⊕ Rest ≃ Site) (vec other : State Site) :
    dot vec other = ∑ tail, (weight tail : ℂ) * dot (slice embed tail vec) (slice embed tail other) := by
  unfold dot
  rw [← Equiv.sum_comp (join embed), Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro tail _
  rw [mul_sum]
  apply sum_congr rfl
  intro cfg _
  have hw : weight (join embed (cfg, tail)) = weight cfg * weight tail := by
    unfold weight
    rw [← Equiv.prod_comp embed, Fintype.prod_sum_type]
    simp [join]
  rw [hw, Complex.ofReal_mul]
  unfold slice
  ring

end
abbrev Two := Config (Fin 2)
def charge (cfg : Two) := (cfg 0).val + (cfg 1).val
def mass (cfg : Two) := Nat.choose 4 (cfg 0).val * Nat.choose 4 (cfg 1).val
def entry (out inp : Two) : ℚ :=
  if charge inp = charge out then (mass inp : ℚ) / Nat.choose 8 (charge out) else 0

def casimirShift (shift : ℤ) (vec : Spin → Spin → ℤ) (left right : Spin) : ℤ :=
  (12 + 2 * (2 - (left.val : ℤ)) * (2 - (right.val : ℤ)) - shift) * vec left right +
  (4 - (left.val : ℤ)) * right.val * vec (left + 1) (right - 1) +
  left.val * (4 - (right.val : ℤ)) * vec (left - 1) (right + 1)

def numerator (src tgt left right : Spin) : ℤ :=
  casimirShift 12 (casimirShift 6 (casimirShift 2 (casimirShift 0
    (fun first second => if first = src ∧ second = tgt then 1 else 0)))) left right

set_option maxHeartbeats 4000000 in
lemma polynomial_check : ∀ src tgt left right : Spin,
    numerator src tgt left right * (Nat.choose 8 (left.val + right.val) : ℤ) =
    if src.val + tgt.val = left.val + right.val then
      (40320 : ℤ) * (Nat.choose 4 src.val * Nat.choose 4 tgt.val : ℕ) else 0 := by
  decide +kernel

theorem casimir_projector (out inp : Two) : entry out inp =
    (numerator (inp 0) (inp 1) (out 0) (out 1) : ℚ) / (20 * 18 * 14 * 8) := by
  have check := polynomial_check (inp 0) (inp 1) (out 0) (out 1)
  change _ * (Nat.choose 8 (charge out) : ℤ) =
    (if charge inp = charge out then 40320 * (mass inp : ℤ) else 0) at check
  have pos := Nat.choose_pos (show charge out ≤ 8 by unfold charge; omega)
  have nz : (Nat.choose 8 (charge out) : ℚ) ≠ 0 := by positivity
  have rational := congrArg (Int.cast : ℤ → ℚ) check
  simp only [Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_ofNat, Int.cast_zero] at rational
  unfold entry
  split
  · rename_i eq
    rw [ite_eq_left eq] at rational
    field_simp
    linarith
  · rename_i eq
    rw [ite_eq_right eq] at rational
    rw [(mul_eq_zero.mp rational).resolve_right nz, zero_div]

#print axioms casimir_projector

def put [DecidableEq Site] (left right : Site) (cfg : Config Site) (arg : Two) : Config Site :=
  Function.update (Function.update cfg left (arg 0)) right (arg 1)

def readPair (left right : Site) (cfg : Config Site) : Two := ![cfg left, cfg right]

def bond [DecidableEq Site] (left right : Site) (vec : State Site) : State Site :=
  fun cfg => ∑ inp : Two, (entry (readPair left right cfg) inp : ℂ) * vec (put left right cfg inp)

lemma slice_bond [DecidableEq Site] [DecidableEq Block] (embed : Block ⊕ Rest ≃ Site)
    (tail : Config Rest) (vec : State Site) (left right : Block) :
    slice embed tail (bond (embed (.inl left)) (embed (.inl right)) vec) =
      bond left right (slice embed tail vec) := by
  funext cfg
  have update (idx : Block) (src : Config Block) (val : Spin) :
      Function.update (join embed (src, tail)) (embed (.inl idx)) val =
        join embed (Function.update src idx val, tail) := by
    funext pos
    obtain ⟨pos, rfl⟩ := embed.surjective pos
    cases pos <;> simp [Function.update_apply, join, apply_ite]
    split <;> simp_all
  simp [slice, bond, put, update, readPair, show ∀ idx : Block,
    join embed (cfg, tail) (embed (.inl idx)) = cfg idx by intro idx; simp [join]]

lemma two_action (vec : State (Fin 2)) (cfg : Two) :
    bond 0 1 vec cfg = ∑ inp : Two, (entry cfg inp : ℂ) * vec inp := by
  have read : readPair 0 1 cfg = cfg := by funext idx; fin_cases idx <;> rfl
  have write (inp : Two) : put 0 1 cfg inp = inp := by funext idx; fin_cases idx <;> rfl
  simp only [bond, read, write]

lemma balance (out inp : Two) : (weight out : ℂ) * entry out inp =
    (weight inp : ℂ) * entry inp out := by
  simp only [entry, weight, Fin.prod_univ_two, mass]
  by_cases eq : charge inp = charge out
  · simp [eq]; ring
  simp [eq, Ne.symm eq]

lemma two_adjoint (vec other : State (Fin 2)) :
    dot (bond 0 1 vec) other = dot vec (bond 0 1 other) := by
  simp only [dot, two_action, map_sum, map_mul, map_ratCast, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro out _
  apply sum_congr rfl
  intro inp _
  linear_combination conj (vec out) * other inp * balance inp out

lemma mass_sum (cfg : Two) : (∑ inp : Two, entry cfg inp) = 1 := by
  let equiv : Spin × Spin ≃ Two :=
    ⟨fun arg => ![arg.1, arg.2], fun arg => (arg 0, arg 1), fun _ => rfl,
      fun arg => by funext idx; fin_cases idx <;> rfl⟩
  rw [← Equiv.sum_comp equiv, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ]
  unfold entry
  have bound : charge cfg ≤ 8 := by unfold charge; omega
  generalize charge cfg = num at *
  interval_cases num <;> decide +kernel

lemma two_idem (vec : State (Fin 2)) : bond 0 1 (bond 0 1 vec) = bond 0 1 vec := by
  funext cfg
  rw [two_action]
  calc
    _ = ∑ inp : Two, (entry cfg inp : ℂ) * bond 0 1 vec cfg := by
      apply sum_congr rfl
      intro inp _
      by_cases eq : charge inp = charge cfg
      · simp only [two_action, entry, eq]
      simp [entry, eq]
    _ = _ := by rw [← sum_mul, ← Rat.cast_sum, mass_sum]; simp

abbrev Outside (inc : Block → Site) := {pos : Site // pos ∉ Set.range inc}
def extendSites (inc : Block → Site) (inj : Function.Injective inc) :
    Block ⊕ Outside inc ≃ Site :=
  (Equiv.sumCongr (Equiv.ofInjective inc inj) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range inc))

section
variable [DecidableEq Site] [Fintype Site]

theorem projection {left right : Site} (ne : left ≠ right) (vec other : State Site) :
    dot (bond left right vec) other = dot vec (bond left right other) ∧
    bond left right (bond left right vec) = bond left right vec := by
  let inc : Fin 2 → Site := ![left, right]
  have inj : Function.Injective inc := by
    intro first second
    fin_cases first <;> fin_cases second <;> simp [inc, ne, Ne.symm ne]
  let embed := extendSites inc inj
  have act (tail : Config (Outside inc)) (src : State Site) :
      slice embed tail (bond left right src) = bond 0 1 (slice embed tail src) :=
    slice_bond embed tail src 0 1
  constructor
  · rw [split_dot embed, split_dot embed vec]
    simp only [act, two_adjoint]
  funext cfg
  obtain ⟨⟨arg, tail⟩, rfl⟩ := (join embed).surjective cfg
  exact congrFun ((act tail (bond left right vec)).trans
    (Eq.trans (by rw [act, two_idem]) (act tail vec).symm)) arg

omit [Fintype Site] in
lemma commute {left right first second : Site} (lf : left ≠ first) (ls : left ≠ second)
    (rf : right ≠ first) (rs : right ≠ second) (vec : State Site) :
    bond left right (bond first second vec) = bond first second (bond left right vec) := by
  funext cfg
  simp only [bond, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro arg _
  apply sum_congr rfl
  intro inp _
  simp only [put, readPair, Function.update_of_ne lf, Function.update_of_ne ls,
    Function.update_of_ne rf, Function.update_of_ne rs, Function.update_of_ne lf.symm,
    Function.update_of_ne ls.symm, Function.update_of_ne rf.symm, Function.update_of_ne rs.symm,
    Function.update_comm rf, Function.update_comm lf, Function.update_comm rs,
    Function.update_comm ls]
  ring

theorem far_pos {left right first second : Site} (lr : left ≠ right) (fs : first ≠ second)
    (lf : left ≠ first) (ls : left ≠ second) (rf : right ≠ first) (rs : right ≠ second)
    (vec : State Site) : 0 ≤ (dot (bond left right vec) (bond first second vec)).re := by
  have adj (src tgt : State Site) := (projection lr src tgt).1
  have adj' (src tgt : State Site) := (projection fs src tgt).1
  have idem (src : State Site) := (projection lr src src).2
  have idem' (src : State Site) := (projection fs src src).2
  have nn := dot_nonneg (bond left right (bond first second vec))
  rwa [adj, idem, adj', ← commute lf ls rf rs, idem', ← adj] at nn
end

def periodic (pos : ZMod L) := bond pos (pos + 1)
def hamiltonian (vec : State (ZMod L)) := ∑ pos, periodic pos vec
omit [NeZero L] in
lemma distinct (len : 9 ≤ L) (pos : ZMod L) : pos ≠ pos + 1 := by
  intro eq
  have one : (1 : ZMod L) = 0 := add_left_cancel (eq.symm.trans (add_zero pos).symm)
  have small := ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega)
  simp [one] at small

lemma energy_identity (len : 9 ≤ L) (vec : State (ZMod L)) :
    dot vec (hamiltonian vec) = ∑ pos, dot (periodic pos vec) (periodic pos vec) := by
  have diag (pos : ZMod L) : dot (periodic pos vec) (periodic pos vec) =
      dot vec (periodic pos vec) := by
    unfold periodic
    rw [(projection (distinct len pos) vec _).1, (projection (distinct len pos) vec vec).2]
  simp_rw [diag]
  simp only [hamiltonian, dot, Finset.sum_apply, mul_sum]
  rw [sum_comm]

section Ground
abbrev Bits (length : ℕ) := ZMod length → Fin 2

def powers (bits : Bits L) : Config (ZMod L) := fun pos =>
  ⟨(bits (pos - 1)).val + (1 - (bits pos).val), by omega⟩

def sign (bits : Bits L) : ℂ := ∏ pos, if bits pos = 0 then (1 : ℂ) else -1

def toggle (pos : ZMod L) (bits : Bits L) : Bits L :=
  Function.update bits pos (1 - bits pos)

omit [NeZero L] in
lemma toggle_twice (pos : ZMod L) : Function.Involutive (toggle pos) := by
  intro bits
  simp [toggle]

lemma toggle_sign (pos : ZMod L) (bits : Bits L) : sign (toggle pos bits) = -sign bits := by
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ pos), ← mul_prod_erase _
    (fun idx => if bits idx = 0 then (1 : ℂ) else -1) (mem_univ pos), ← neg_mul]
  congr 1
  · simp only [toggle, Function.update_self]
    generalize bits pos = val
    fin_cases val <;> norm_num
  apply prod_congr rfl
  intro idx hi
  simp [toggle, (mem_erase.mp hi).1]

def ket [Fintype Site] [DecidableEq Site] (src : Config Site) : State Site := fun cfg =>
  if cfg = src then (weight src : ℂ)⁻¹ else 0

lemma bond_ket_merge [Fintype Site] [DecidableEq Site] {pos next : Site} (ne : pos ≠ next)
    (src tgt : Config Site) (outside : ∀ idx, idx ≠ pos → idx ≠ next → src idx = tgt idx)
    (same : charge (readPair pos next src) = charge (readPair pos next tgt)) :
    bond pos next (ket src) = bond pos next (ket tgt) := by
  let rest := (univ.erase pos).erase next
  let scale (cfg : Config Site) := ∏ idx ∈ rest, (Nat.choose 4 (cfg idx).val : ℝ)
  have scale_eq : scale src = scale tgt := by
    apply prod_congr rfl
    intro idx hi
    simp [rest] at hi
    rw [outside idx hi.2 hi.1]
  funext cfg
  let read := readPair pos next
  have form (arg : Config Site) : bond pos next (ket arg) cfg =
      if charge (read arg) = charge (read cfg) ∧ (∀ idx, idx ≠ pos → idx ≠ next → cfg idx = arg idx)
      then (Nat.choose 8 (charge (read cfg)) : ℂ)⁻¹ * (scale arg : ℂ)⁻¹ else 0 := by
    have hw : weight arg = mass (read arg) * scale arg := by
      unfold weight
      rw [← mul_prod_erase _ _ (mem_univ pos), ← mul_prod_erase (univ.erase pos) _
        (mem_erase.mpr ⟨ne.symm, mem_univ _⟩)]
      simp [mass, read, readPair, scale, rest, mul_assoc]
    have nz : (mass (read arg) : ℂ) ≠ 0 := by
      have hp := (weight_pos arg).ne'
      rw [hw] at hp
      exact_mod_cast left_ne_zero_of_mul hp
    have test (inp : Two) : put pos next cfg inp = arg ↔ inp = read arg ∧
        (∀ idx, idx ≠ pos → idx ≠ next → cfg idx = arg idx) := by
      constructor
      · rintro rfl
        constructor
        · funext idx
          fin_cases idx <;> simp [read, readPair, put, ne]
        intro idx hl hr
        simp [put, hl, hr]
      rintro ⟨rfl, agree⟩
      funext idx
      by_cases hl : idx = pos
      · simp [hl, put, read, readPair, ne]
      by_cases hr : idx = next
      · simp [hr, put, read, readPair]
      simp [put, hl, hr, agree idx hl hr]
    unfold bond ket
    rw [sum_eq_single_of_mem (read arg) (mem_univ _)]
    · simp only [test, hw, true_and]
      change (entry (read cfg) (read arg) : ℂ) * _ = _
      unfold entry
      by_cases he : charge (read arg) = charge (read cfg)
      · by_cases ha : ∀ idx, idx ≠ pos → idx ≠ next → cfg idx = arg idx
        · simp [he]; field_simp
        simp [he, ha]
      simp [he]
    intro inp _ different
    simp [test, different]
  rw [form, form, scale_eq, show charge (read src) = charge (read tgt) from same]
  have iff : (∀ idx, idx ≠ pos → idx ≠ next → cfg idx = src idx) ↔
      (∀ idx, idx ≠ pos → idx ≠ next → cfg idx = tgt idx) := by
    exact forall_congr' fun idx => forall_congr' fun hl => forall_congr' fun hr => by
      rw [outside idx hl hr]
  simp only [iff]

def ground : State (ZMod L) := fun cfg => ∑ bits : Bits L, sign bits * ket (powers bits) cfg

lemma ket_merge (len : 9 ≤ L) (pos : ZMod L) (src tgt : Config (ZMod L))
    (outside : ∀ idx, idx ≠ pos → idx ≠ pos + 1 → src idx = tgt idx)
    (same : charge (readPair pos (pos+1) src) = charge (readPair pos (pos+1) tgt)) :
    periodic pos (ket src) = periodic pos (ket tgt) :=
  bond_ket_merge (distinct len pos) src tgt outside same

lemma ground_bond (len : 9 ≤ L) (pos : ZMod L) : periodic pos ground = 0 := by
  have merge (bits : Bits L) : periodic pos (ket (powers (toggle pos bits))) =
      periodic pos (ket (powers bits)) := by
    apply ket_merge len
    · intro idx hl hr
      simp [powers, toggle, hl, show idx - 1 ≠ pos from mt sub_eq_iff_eq_add.mp hr]
    have ne := distinct len pos
    have prev : pos - 1 ≠ pos := mt sub_eq_iff_eq_add.mp ne
    simp [charge, readPair, powers, toggle, prev, ne.symm]
    generalize bits pos = val
    fin_cases val <;> simp <;> omega
  funext cfg
  have expand : periodic pos ground cfg =
      ∑ bits : Bits L, sign bits * periodic pos (ket (powers bits)) cfg := by
    simp only [periodic, ground, bond, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have flip := Equiv.sum_comp (toggle_twice pos).toPerm
    (fun bits => sign bits * periodic pos (ket (powers bits)) cfg)
  change (∑ bits, sign (toggle pos bits) * periodic pos (ket (powers (toggle pos bits))) cfg) = _ at flip
  simp only [toggle_sign, merge, neg_mul, sum_neg_distrib] at flip
  rw [expand, Pi.zero_apply]
  exact neg_eq_self.mp flip

theorem ground_exists (len : 9 ≤ L) : ∃ vec : State (ZMod L), vec ≠ 0 ∧ hamiltonian vec = 0 := by
  refine ⟨ground, ?_, by simp [hamiltonian, ground_bond len]⟩
  let seed : Bits L := fun pos => if pos = 0 then 1 else 0
  have unique (bits : Bits L) (eq : powers seed = powers bits) : bits = seed := by
    have step (pos : ZMod L) := congrArg Fin.val (congrFun eq (pos + 1))
    simp only [powers, add_sub_cancel_right] at step
    have init := step 0
    have one : (1 : ZMod L) ≠ 0 := by simpa using (distinct len (0 : ZMod L)).symm
    simp [seed, one] at init
    have allNat (num : ℕ) : bits (num : ZMod L) = seed num := by
      induction num with
      | zero => simp [seed]; omega
      | succ num ih =>
        rw [Nat.cast_succ]
        have := step num
        omega
    funext pos
    simpa using allNat pos.val
  intro zero
  have bad := congrFun zero (powers seed)
  change (∑ bits : Bits L, sign bits * ket (powers bits) (powers seed)) = 0 at bad
  rw [sum_eq_single_of_mem seed (mem_univ _)] at bad
  · have sn : sign seed ≠ 0 := prod_ne_zero_iff.mpr fun idx _ => by split <;> norm_num
    have wn := (weight_pos (powers seed)).ne'
    simp [ket, sn, wn] at bad
  intro bits _ ne
  simp [ket, mt (unique bits) ne]
end Ground
#print axioms ground_exists

lemma dot_H (vec other : State (ZMod L)) : dot vec (hamiltonian other) =
    ∑ pos, dot vec (periodic pos other) := by
  simp only [hamiltonian, dot, Finset.sum_apply, mul_sum]; rw [sum_comm]

theorem H_adjoint (len : 9 ≤ L) (vec other : State (ZMod L)) :
    dot (hamiltonian vec) other = dot vec (hamiltonian other) := by
  rw [← dot_sym, dot_H, map_sum, dot_H]
  apply sum_congr rfl
  intro pos _
  rw [dot_sym]
  exact (projection (distinct len pos) vec other).1
end P87
