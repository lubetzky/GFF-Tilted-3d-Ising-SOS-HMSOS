-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticAssembly
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # The actual marked quadratic choices grouped by retained degree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessEndpoint_sampledQuadraticSector_eq_zero_of_degree_ne
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (he : (∑ i : Fin (r + 1), e.val i) ≠ 2) :
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) = 0 := by
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
  let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  let f' (i : Fin (r + 1)) := (f i).val + 2
  let slot := jetKernelOneStepInputEnum f'
  let role := firstTreeChoiceRole (fun j => decide ((y (slot.symm j).1 (slot.symm j).2).1.1.val % 2 = 0))
    ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
  have hrole : role = jetKernelOneStepInputRole S (fun i j => (y i j).1) := by
    exact finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)
  have hcount : firstTreeRoleCount role .external ≠ 2 := by
    rwa [hrole, jetKernelOneStepInputRole_external_count]
  have h := witnessEndpoint_sampledQuadraticChoice_eq Γ C b w v c mark root t
    ⟨p, fun i => (S i).val⟩
  dsimp only at h
  simp only [p, Equiv.apply_symm_apply] at h
  exact h.trans (dite_eq_right hcount)

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed quadratic readout of each sampled
marked order is a sum over complete input words, retained selections
of total size two and their actual colour profiles. The factorial
normalization is supplied by the marked-order identity. -/
theorem witnessEndpoint_sampledQuadraticChoices_eq_degreeTwoSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (t : ℂ) :
    let term (a : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) :=
      topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ C b w (fun l => t • v l) c mark root a)
    (∑ a, term a) =
      ∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
          if (∑ i : Fin (r + 1), e.val i) = 2 then
            ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
              ∑ profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
                ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                    (fun i j => decide ((y i j).1.1.val % 2 = 0)) = profile},
                  term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y.val⟩)
          else 0 := by
  intro term
  rw [finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) term]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h
  · rfl
  · apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro profile _
    apply Finset.sum_eq_zero
    intro y _
    exact witnessEndpoint_sampledQuadraticSector_eq_zero_of_degree_ne Γ C b w v c mark root t
      f e S y.val h

end TiltedIsing.Impl.Transfer
