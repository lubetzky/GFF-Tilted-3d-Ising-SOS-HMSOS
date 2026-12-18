-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryLogSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTrimReconstruction
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget

/-! # Signed Taylor reconstruction of the grouped ordinary successor -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The ordinary retained cuts of the grouped input reconstruct the
prepared coordinate after Taylor restoration and kinetic subtraction.
The contact at each local label is the signed sum over those same cuts. -/
theorem finiteWindowGroupedOrdinaryTrim_coord_eq_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let V := packet9PilotAmplitudeHistory w g J 0
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1 + z'
    let C := P.shellCovariance c w.L j z
    let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let word (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (U p.1.val 0 p.2 Fin.elim0)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U
      (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → Fin (p.1+1)) p.2.1 p.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (m := 0) (d p)
      (K p).degree_even (K p).degree_pos (Nat.zero_le 2)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) := (∑' p, nativePositionContactAmplitude
      (trim p) G (K p).colors ζ (ν p) l) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let branch (p : I) := ∑ t, b.coord u (Q (finiteWindowTransferWord w (K p).colors
      ((trim p).directions t) Fin.elim0 (ζ⁻¹ ^ ((K p).degree/2) • (trim p).measure G (ν p) t)))
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ A, b.coord u (Q' A) = b.coord u A) →
    scalarPart (V j) ≠ 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ f β, Even f → 0 < f → IsFiniteMeasure (U f 0 β Fin.elim0).variation) →
    (∀ v, HasSum (fun p => b.coord v (Q (word p))) (b.coord v (Q X))) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    Summable branch ∧
      (∑' p, branch p) +
        (∑ l, (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c w.L T a (b.coord u)
          (labels.colors 0 l) (fun k => (labels.directions 0 l k).map ![(1,0),(0,1)]) 0 * contact l) =
        b.coord u (Q' (gmt20NativeShellInput P c w.L z' (logNormalized (V (j+1))))) := by
  classical
  intro c T P R hR hT ht hrt hhalf V z z' ζ C X Q Q' b a word I K d ν trim G contact labels branch
    hNeutral hMask hVac hVacLog hV hRows hMass
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let : Fact (0 < (R/2)*T) := hhalf
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
    rw [← hMask (Q A)]
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  let (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hWeight (p : I) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν p).variation) < ⊤ := by
    have hp := (ENNReal.le_tsum p).trans_lt hMass
    change nativeJetMass T κ ρ R R (d p) (ν p) < ⊤ at hp
    rw [nativeJetMass] at hp
    exact ENNReal.lt_top_of_mul_ne_top_right hp.ne (by positivity)
  have hBranch (p : I) (t : (trim p).Branch) :
      IsFiniteMeasure ((trim p).measure G (ν p) t).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T (trim p) t (K p).degree_pos T κ R hR hκ
      (ν p) (hWeight p)
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hContact (l : NativePositionLocalLabel 0) :
      Summable (fun p : I => nativePositionContactAmplitude (trim p) G (K p).colors ζ (ν p) l) := by
    let A (p : I) := nativePositionContactAmplitude (trim p) G (K p).colors ζ (ν p) l
    let W := ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (labels.directions 0 l))
    let M := 72 * ‖ζ⁻¹‖ₑ + 24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ
    have hW : W ≠ 0 := by
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      unfold nativeJetContactWeight
      exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hTop : W * (∑' p, ‖A p‖ₑ) < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      calc
        _ ≤ ∑' p, M * nativeJetMass T κ ρ R R (d p) (ν p) :=
          ENNReal.tsum_le_tsum fun p => nativePositionOrdinaryContact_weighted_half_le
            (trim p) T κ ρ R hR hR1 hκ hρ (K p).colors ζ (ν p) l
        _ < ⊤ := by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top (by dsimp [M]; finiteness) hMass
    exact (tsum_enorm_ne_top_iff_summable_norm.mp
      (ENNReal.lt_top_of_mul_ne_top_right hTop.ne hW).ne).of_norm
  have hRawMass : (∑' r, finiteWindowGroupedCutMass w g j κ ρ R R U Fin.elim0
      (Fin.elim0 : Fin 0 → Fin (r+1))) < ⊤ := by
    unfold nativeJetFamilyMass at hMass
    rwa [ENNReal.tsum_sigma'] at hMass
  have hRaw := finiteWindowGroupedOrdinaryLog_hasSum_of_incoming w g j κ ρ R hκ.le hρ hR U J
    u hu hNeutral hMask₀ hVac hVacLog hV hRows hRawMass
  have hPaired {f : ℕ} (β : Fin f → Bool × Bool) (d₀ : Fin f → List (Fin 2)) (μ : VM f 0) :
      finiteWindowTransferWord w β d₀ Fin.elim0 μ =
        nativeSuccessorPairedJetWord c w.L T a β d₀ μ := by
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _]
    exact finiteWindowTransferWord_zeroTransfer_eq_paired w β d₀ μ
  have hRawPaired : HasSum (fun p : I =>
      b.coord u (nativeSuccessorPairedJetWord c w.L T a (K p).colors (d p) (ν p)))
      (b.coord u (logNormalized (V (j+1)))) := by
    change HasSum (fun p : I => b.coord u (finiteWindowTransferWord w (K p).colors (d p)
      Fin.elim0 (ν p))) _ at hRaw
    simpa only [hPaired] using hRaw
  have hScaled : HasSum (fun p : I => ζ⁻¹ ^ ((K p).degree/2) *
      b.coord u (Q (nativeSuccessorPairedJetWord c w.L T a (K p).colors (d p) (ν p))))
      (ζ⁻¹ ^ (u.card/2) * b.coord u (logNormalized (V (j+1)))) := by
    refine (hRawPaired.mul_left (ζ⁻¹ ^ (u.card/2))).congr_fun fun p => ?_
    rw [hMask₀]
    by_cases hp : u.card = (K p).degree
    · rw [hp]
    · rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c w.L T a _ _ _ hp, mul_zero, mul_zero]
  simpa only [branch, hPaired] using
    finiteWindowOrdinaryTrim_coord_eq_of_raw_hasSum (fun p : I => (K p).degree) d trim
      w g j κ hκ (fun p => (K p).colors) u ν (logNormalized (V (j+1)))
      hNeutral hMask hWeight hBranch hContact hScaled

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
