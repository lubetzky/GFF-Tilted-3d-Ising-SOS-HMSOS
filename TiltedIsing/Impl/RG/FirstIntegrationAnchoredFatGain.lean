-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationCanonicalAnchoring
public import TiltedIsing.Impl.RG.FirstIntegrationCanonicalFatGain
import Mathlib.Tactic

/-! # Determinant and exceptional-field bounds for canonical patches

§5.3 [`sec:first-integration`]. The chosen support is the actual canonically anchored
construction, and not an independently quantified balanced matrix.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

 theorem firstIntegrationSupport_dual_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) :
    (S.translate a).dual = S.dual.translate (-a) := by
  apply selectedPatchSupport_ext <;> funext i <;>
    simp [SelectedPatchSupport.translate,SelectedPatchSupport.dual,add_comm]

 theorem firstIntegrationRecenter_restore (P : SelectedPatchPattern) :
    (firstIntegrationRecenter P).translate (firstIntegrationSupportOrigin P) = P := by
  rw [firstIntegrationRecenter,firstIntegrationPattern_translate_add,neg_add_cancel,
    firstIntegrationPattern_translate_zero]

 theorem firstIntegrationSupport_black_range_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) :
    Set.range (S.translate a).black = (fun x => x+a) '' Set.range S.black := by
  exact Set.range_comp (fun x => x+a) S.black

 theorem firstIntegrationSupport_white_range_translate {n t : ℕ}
    (S : SelectedPatchSupport n t) (a : HexCoord) :
    Set.range (S.translate a).white = (fun x => x+a) '' Set.range S.white := by
  exact Set.range_comp (fun x => x+a) S.white

/-- Conditional gain for the fixed, canonically anchored construction.
The only literature inputs are the two entropy-patch inputs.
The exceptional count is for columns, the actual transformed black forms. -/
theorem firstIntegrationAnchoredFatGain_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) (w : LiquidHoneycombWeights)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε R : {r : ℝ // 0 < r}, ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ P : SelectedPatchPattern, IsFat (coveredRegion (P.tiles : Set _)) ε R →
      ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
        (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) = firstIntegrationCanonicalData L P T ∧
        n = P.edges.card ∧ Set.range S.black = (P.black : Set HexCoord) ∧
        Set.range S.white = (P.white : Set HexCoord) ∧
        Real.exp ((freeDimerPressure w-η)*P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ ∧
        (Fintype.card S.Residual : ℝ) ≤ η*P.edges.card ∧
        (Fintype.card S.dual.Residual : ℝ) ≤ η*P.edges.card := by
  obtain ⟨ε,R,L,T,hgain⟩ := firstIntegrationCanonicalFatGain_of_externalInputs
    hexistence hpressure w η hη
  refine ⟨ε,R,L,T,fun P hfat => ?_⟩
  let a := firstIntegrationSupportOrigin P
  let Q := firstIntegrationRecenter P
  have hQ : IsFat (coveredRegion (Q.tiles : Set _)) ε R :=
    firstIntegrationPattern_translate_fat P (-a) ε R hfat
  obtain ⟨n,t,S,heq,hn,hB,hW,hdet,hr,hrw,_⟩ := hgain Q 0 hQ
  have hc : Q.edges.card = P.edges.card := firstIntegrationPattern_translate_card P (-a)
  have hb : Set.range (S.translate a).black = (P.black : Set HexCoord) := by
    rw [firstIntegrationSupport_black_range_translate,hB,← Finset.coe_image,
      ← firstIntegrationPattern_translate_black]
    exact congrArg (fun Q => (Q.black : Set HexCoord)) (firstIntegrationRecenter_restore P)
  have hw : Set.range (S.translate a).white = (P.white : Set HexCoord) := by
    rw [firstIntegrationSupport_white_range_translate,hW,← Finset.coe_image,
      ← firstIntegrationPattern_translate_white]
    exact congrArg (fun Q => (Q.white : Set HexCoord)) (firstIntegrationRecenter_restore P)
  refine ⟨n,t,S.translate a,?_,hn.trans hc,hb,hw,?_,?_,?_⟩
  · change firstIntegrationDataTranslate a ⟨n,t,S⟩ = _
    rw [heq]
    rfl
  · simpa only [selectedPatchMatrix_translate,hc] using hdet
  · simpa only [selectedPatch_residual_card_translate,hc] using hr
  · simpa only [firstIntegrationSupport_dual_translate,selectedPatch_residual_card_translate,hc]
      using hrw

end TiltedIsing.Impl.RG
