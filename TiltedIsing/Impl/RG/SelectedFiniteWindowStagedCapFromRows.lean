-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWordCompression
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTranslation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving

/-! # The staged base cap from full ordinary word reads -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TwoRun TwoRun.PlaneContract

private theorem ordinaryFullRead_of_conserving
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (j : ℕ)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (hScalar : scalarPart (ordinary w g (j+1) w.L) = 0)
    (hFinite : ∀ p : SelectedScalarInputWord, IsFiniteMeasure (v ⟨p.1.val,p.2,Fin.elim0⟩).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let b := basis (irDim c w.L)
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L
      (zAt w g (j+1)) (ordinary w g (j+1) w.L)
    let y (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    let word (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (v (y p))
    (∀ u, u.Nonempty →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
      HasSum (fun p => b.coord u (word p)) (b.coord u X)) →
    ∀ u, HasSum (fun p => b.coord u (word p)) (b.coord u X) := by
  classical
  intro c T b X y word hRead u
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let (p : SelectedScalarInputWord) : IsFiniteMeasure (v (y p)).variation := hFinite p
  have hZero (hX : b.coord u X = 0) (hRows : ∀ p, b.coord u (word p) = 0) :
      HasSum (fun p => b.coord u (word p)) (b.coord u X) := by
    simp only [hX, hRows]
    exact hasSum_zero
  by_cases hu : u.Nonempty
  · by_cases hNeutral : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1
    · exact hRead u hu hNeutral
    by_cases hPhi : ∀ l ∈ u, InPhiBlock l
    · have hX : ∀ x, nativeOrdinaryTranslate c w.L T x X = X := fun x =>
        nativeOrdinaryTranslate_shellInput_of_fixed _ _ _ _ _ _ _
          (finiteWindowOrdinary_translate w hL g w.L w.pos (j+1) x)
      refine hZero (not_ne_iff.mp (fun h => hNeutral
        (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c w.L T X hX u hPhi h))) fun p => ?_
      refine finiteWindowTransferWord_coord_eq_zero_of_nonconserving w p.1.property.1 _ _
        Fin.elim0 (v (y p)) u ?_
      simpa only [Fin.prod_univ_zero] using not_forall.mp hNeutral
    · have hX : phiProjection _ X = X := by
        apply phiProjection_shellInput
        change phiProjection _ (logNormalized (partialWick _ _)) = logNormalized (partialWick _ _)
        rw [phiProjection_log, phiProjection_partialWick]
      exact hZero (coord_eq_zero_of_phiProjection_fixed X hX u hPhi) (fun p =>
        finiteWindowTransferWord_coord_eq_zero_of_not_all_phi w _ _ Fin.elim0 (v (y p)) u hPhi)
  · have hu₀ := Finset.not_nonempty_iff_eq_empty.mp hu
    subst u
    refine hZero ?_ fun p =>
      finiteWindowTransferWord_coord_eq_zero_of_card_ne w _ _ Fin.elim0 (v (y p))
        ∅ (by simpa using p.1.property.2.ne)
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _ hScalar

private theorem stagedCap_of_fullSectorMass
    (w : Window) (H κ ρ : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ)
    (j : ℕ) (v : ∀ y : SectorWord 0, VM y.1 0) (a : PreparedCoords w)
    (hFinite : ∀ p : SelectedScalarInputWord, IsFiniteMeasure (v ⟨p.1.val,p.2,Fin.elim0⟩).variation)
    (hRead : ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
      (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩))) (a u)) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := stagedScale j
    letI : Fact (0 < R*T) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    stagedOrdinaryNuExt w H κ j a ≤ nativeJetFamilyMass (fun q : SectorWord 0 => q.1)
      T κ ρ R R (fun q => selectedPlaneDirections ∘ q.2.1) v := by
  intro T R
  have hR := stagedScale_pos j
  let : Fact (0 < R*T) :=
    ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  let y := groupedReceivingLabel (Fin.elim0 : Fin 0 → Fin 3)
  let M (q : SectorWord 0) : ℝ≥0∞ :=
    nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (v q)
  have hPoint (p : SelectedScalarInputWord) :
      ordinaryJetMass T κ H R R (selectedPlaneDirections ∘ p.2) (v (y p)) ≤ M (y p) := by
    dsimp only [M, y, groupedReceivingLabel]
    rw [nativeJetMass_zeroSources]
    unfold ordinaryJetMass
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hH hHρ _) (pow_nonneg (Real.sqrt_nonneg _) _)) (pow_nonneg hR.le _))
      (sq_nonneg R)
  let U (p : SelectedScalarInputWord) : VM p.1.val 0 := v ⟨p.1.val,p.2,Fin.elim0⟩
  have hStage := stagedOrdinaryNuExt_le_of_fullWordSums w H κ j a U hFinite hRead
  change stagedOrdinaryNuExt w H κ j a ≤
    ∑' p : SelectedScalarInputWord, ordinaryJetMass T κ H R R
      (selectedPlaneDirections ∘ p.2) (U p) at hStage
  have hSum : (∑' p : SelectedScalarInputWord, ordinaryJetMass T κ H R R
      (selectedPlaneDirections ∘ p.2) (U p)) ≤ ∑' p : SelectedScalarInputWord, M (y p) :=
    ENNReal.tsum_le_tsum hPoint
  have hInj : Function.Injective y := groupedReceivingLabel_injective _
  have hGroup : (∑' p : SelectedScalarInputWord, M (y p)) ≤ ∑' q : SectorWord 0, M q :=
    ENNReal.tsum_comp_le_tsum_of_injective hInj M
  exact hStage.trans (hSum.trans hGroup)

/-- Translation and the scalar-free successor give a full staged presentation
from conserving ordinary reads and the physical-period row budget. -/
theorem fullOrdinaryRead_and_stagedCap_of_conservingRowsAt
    (w : Window) (hL : 1 ≤ w.L) (g κ H ρ : ℝ) (hκ : 0 ≤ κ) (hH : 0 ≤ H)
    (hρ : 0 < ρ) (hHρ : H ≤ ρ) (j : ℕ) (Irr Loc : ℝ≥0∞) (hBudget : Irr + Loc < ⊤)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (hv : RowsAt w g κ ρ (j+1) w.L w.pos Irr Loc v)
    (hScalar : scalarPart (ordinary w g (j+1) w.L) = 0) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let b := basis (irDim c w.L)
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L
      (zAt w g (j+1)) (ordinary w g (j+1) w.L)
    let y (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    let word (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (v (y p))
    (∀ u, u.Nonempty →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
      HasSum (fun p => b.coord u (word p)) (b.coord u X)) →
    (∀ u, HasSum (fun p => b.coord u (word p)) (b.coord u X)) ∧
      stagedOrdinaryNuExt w H κ (j+1) (fun u => b.coord u X) ≤ Irr + Loc := by
  classical
  intro c T b X y word hRead
  let R := ((2 : ℝ) ^ (j+1))⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let d (q : SectorWord 0) := selectedPlaneDirections ∘ q.2.1
  have hMass : nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ R R d v ≤ Irr + Loc := by
    have h := hv.1
    change nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ R R d v ≤ Irr+Loc at h
    simpa only [nativeJetFamilyMassAt, dite_eq_left (show 0 < R*T from Fact.out)] using h
  let hFinite (p : SelectedScalarInputWord) : IsFiniteMeasure (v (y p)).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      p.1.property.2 (d (y p)) _ ((ENNReal.le_tsum (y p)).trans_lt (hMass.trans_lt hBudget))
  have hFull := ordinaryFullRead_of_conserving w hL g j v hScalar hFinite hRead
  have hStaged := stagedCap_of_fullSectorMass w H κ ρ hH hHρ (j+1) v
    (fun u => b.coord u X) hFinite hFull
  exact ⟨hFull, hStaged.trans hMass⟩

/-- The ordinary prepared base has zero staged cost at zero coupling at
every depth. Its presentation is the empty list of restored words. -/
theorem stagedOrdinaryNuExt_preparedOrdinary_zero (w : Window) (H κ : ℝ) (j : ℕ) :
    stagedOrdinaryNuExt w H κ j (fun u => (basis _).coord u
      (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
        (zAt w 0 j) (ordinary w 0 j w.L))) = 0 := by
  have hz : zAt w 0 j = 0 := by
    simp only [zAt, localAt, finiteWindow_ordinary_zero_coupling, scalarRatio_zero_potential]
  refine le_antisymm ?_ bot_le
  refine (stagedOrdinaryNuExt_le w H κ j [] ?_).trans (le_refl 0)
  simp only [stagedOrdinaryListValue, List.map_nil, List.sum_nil, hz,
    finiteWindow_ordinary_zero_coupling, nativeShellInput_free, map_zero]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
