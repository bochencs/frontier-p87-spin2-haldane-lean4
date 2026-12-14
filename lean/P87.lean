import P87.Transfer
import P87.Decode
import P87.Block0
import P87.Block1
import P87.Block2
import P87.Block3
import P87.Block4
import P87.Block5
import P87.Block6
import P87.Block7
import P87.Block8
import P87.Block9
import P87.Block10
import P87.Block11
import P87.Block12
import P87.Block13
import P87.Block14
import P87.Block15
import P87.Block16

namespace P87
noncomputable section

theorem all_blocks (num : Fin 17) : certify num = true := by
  apply certified
  fin_cases num
  · exact block0_checked
  · exact block1_checked
  · exact block2_checked
  · exact block3_checked
  · exact block4_checked
  · exact block5_checked
  · exact block6_checked
  · exact block7_checked
  · exact block8_checked
  · exact block9_checked
  · exact block10_checked
  · exact block11_checked
  · exact block12_checked
  · exact block13_checked
  · exact block14_checked
  · exact block15_checked
  · exact block16_checked

theorem four_site : FourPSD := local_positive all_blocks

variable {L : ℕ} [NeZero L]

def exchange (out inp : Two) : ℚ :=
  (casimirShift 12 (fun left right => if left = inp 0 ∧ right = inp 1 then 1 else 0)
    (out 0) (out 1) : ℚ) / 2

def heisenberg (vec : State (ZMod L)) : State (ZMod L) := fun cfg =>
  ∑ pos : ZMod L, ∑ inp : Two, (exchange (readPair pos (pos + 1) cfg) inp : ℂ) *
    vec (put pos (pos + 1) cfg inp)

def path (param : ℝ) (vec : State (ZMod L)) : State (ZMod L) :=
  ((1 - param : ℝ) : ℂ) • hamiltonian vec + (param : ℂ) • heisenberg vec

theorem projector_gap (len : 9 ≤ L) :
    (∃ vec : State (ZMod L), vec ≠ 0 ∧ path 0 vec = 0) ∧
    (∀ vec : State (ZMod L), 3 / 16 * (dot vec (path 0 vec)).re ≤
      (dot vec (path 0 (path 0 vec))).re) ∧
    (∀ vec : State (ZMod L), vec ≠ 0 → ∀ ev : ℂ, path 0 vec = ev • vec →
      ev.im = 0 ∧ (ev = 0 ∨ 3 / 16 ≤ ev.re)) := by
  simpa [path] using endpoint_of_four four_site len

def UniformGap (param gap : ℝ) : Prop :=
  param ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < gap ∧ ∃ cutoff : ℕ, ∀ size : ℕ, [NeZero size] →
    cutoff ≤ size → Even size → ∃ energy : ℝ,
      (∃ vec : State (ZMod size), vec ≠ 0 ∧ path param vec = (energy : ℂ) • vec) ∧
      (∀ vec : State (ZMod size), vec ≠ 0 → ∀ ev : ℂ, path param vec = ev • vec →
        ev.im = 0 ∧ (ev = energy ∨ energy + gap ≤ ev.re))

theorem frontier_projector : UniformGap 0 (3 / 16) := by
  refine ⟨by norm_num, by norm_num, 9, ?_⟩
  intro size inst len _
  obtain ⟨groundState, _, spectrum⟩ := projector_gap len
  exact ⟨0, by simpa using groundState, by simpa using spectrum⟩

#print axioms all_blocks
#print axioms four_site
#print axioms projector_gap
#print axioms frontier_projector

end
end P87
