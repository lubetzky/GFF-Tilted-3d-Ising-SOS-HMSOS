-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCornerFamily
public import TiltedIsing.Impl.RG.RouteBReferenceNativeIncomingMarked
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeRows
import TiltedIsing.Impl.Reference.NativeColumnCornerEstimate
import TiltedIsing.Impl.Reference.NativeColumnSymmetry
import TiltedIsing.Impl.Reference.NativeUVRawLimit
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Opposite-chirality probe cancellation in the period limit -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The zero-mode probe of the opposite chirality vanishes in the period
limit of the full selected incoming potential. A single disc serves
all depths and both incoming chiralities. -/
theorem routeB_selectedNativeOppositeProbe_tendsto_zero_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ)
        (g : ℂ), g ∈ ball (0 : ℂ) d → ∀ j,
        let D := packet7C3SelectedChart P i
        Tendsto (fun L : ℝ => nativeOutgoingProbe D g (-w) L j
          (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian g w w j L)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hWords⟩ := routeB_selectedNativeIncomingMarked_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d₁, κ, ρ, hd₁, hκ, _, hρ, _, hRun⟩ := hWords P hs 1 1 one_pos
  obtain ⟨d₂, hd₂, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  obtain ⟨d₃, hd₃, hUV⟩ := selectedNativeUVInteractionLimit_eventually P
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_⟩
  intro i w g hg j D
  have hSmall₁ : g ∈ ball (0 : ℂ) d₁ := ball_subset_ball (min_le_left _ _) hg
  have hSmall₂ : ‖g‖ < d₂ := (mem_ball_zero_iff.mp hg).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₃ : g ∈ ball (0 : ℂ) d₃ := ball_subset_ball
    ((min_le_right _ _).trans (min_le_right _ _)) hg
  obtain ⟨I, labels, U, V, _, hPlane, hCmp, hRead⟩ := hRun i w g hSmall₁ j
  let c := packet7InitialRadius D
  let T (L : ℝ) := c/2 * L
  let R := ((2 : ℝ)^j)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let A (k : ℕ) (L : ℝ) := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
    c packet7Gaussian g w w k L
  let read (n : ℤ × ℤ) (L : ℝ) := nativeSourceProbe c L n (-w) (-w) (A j L)
  have hR : 0 < R := by dsimp [R]; positivity
  let : Fact (0 < R * (1 : ℝ)) := ⟨by simpa using hR⟩
  have hT : Tendsto T atTop atTop :=
    Tendsto.const_mul_atTop (half_pos (packet7InitialRadius_pos D)) tendsto_id
  let f := labels.degree 1
  let dirs := labels.directions 1
  have hMass := nativeJetFamilyMassAt_le_plane f (fun _ => ⟨.inr 0⟩) 1 κ ρ R R hκ.le dirs V
  have hFinite : nativeJetFamilyMass f 1 κ ρ R R dirs V < ⊤ := by
    have h := hMass.trans_lt hPlane
    rwa [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*1)] at h
  letI : ∀ t, IsFiniteMeasure (V t).variation := fun t =>
    isFiniteMeasure_variation_of_nativeJetMass_lt_top 1 κ ρ R R hκ.le hρ hR
      (labels.positive 1 t) (dirs t) (V t) ((ENNReal.le_tsum t).trans_lt hFinite)
  let corners : Finset (ℤ × ℤ) := {(0,0), (-1,0), (0,-1), (-1,-1)}
  have hDiff (n : ℤ × ℤ) (hn : n ∈ corners) :
      Tendsto (fun L => read (0,0) L - read n L) atTop (𝓝 0) := by
    have hCoords (n' : ℤ × ℤ) (hn' : n' ∈ corners) :
        (n'.1 = -1 ∨ n'.1 = 0) ∧ (n'.2 = -1 ∨ n'.2 = 0) := by
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hn'
      rcases hn' with rfl | rfl | rfl | rfl <;> simp
    have hSet : ({(0,0), n} : Finset (ℤ × ℤ)) ⊆ corners := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [corners]
      · exact hn
    refine routeB_nativeCornerDifference_tendsto_of_matchedWords D (-w) a (0,0) n
      (Or.inr rfl) (Or.inr rfl) (hCoords n hn).1 (hCoords n hn).2 f (labels.colors 1)
      dirs κ ρ R hκ.le hρ hR U V (A j) hPlane hCmp ?_
    filter_upwards [hRead, eventually_nativeMarkedContactModes_in_lowShell D j corners] with L hL hModes
    intro hPos
    letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hPos⟩
    obtain ⟨hFin, hSum⟩ := hL hPos
    refine ⟨(hModes (0,0) (by simp [corners])).1, (hModes n hn).1, hFin, ?_⟩
    intro k hk
    obtain ⟨hkIR, hkLow⟩ := hModes k (hSet hk)
    let Q := nativeReceivingLowModeProjection c L j
    have hProj (Y : Alg (irDim c L)) :
        nativeSourceProbe c L k (-w) (-w) (Q Y) = nativeSourceProbe c L k (-w) (-w) Y := by
      simp only [nativeSourceProbe_eq_twoPointKernel, ← nativeNeutralCornerContactRead_diagonal c L k hkIR]
      exact nativeNeutralCornerContactRead_lowModeProjection c L j k k hkIR hkIR
        (-w) (-w) false true hkLow hkLow Y
    obtain ⟨_, _, hProbe⟩ :=
      routeB_nativeDiagonalProbe_eq_neutralCoord c L (T L) k (-w) hkIR
    let u : Finset (Fin (4 * irDim c L)) :=
      {phiIdx (irEquiv c L (⟨k,hkIR⟩,-w)) true, phiIdx (irEquiv c L (⟨k,hkIR⟩,-w)) false}
    let scale : ℂ := (L : ℂ)^2 * (if
      phiIdx (irEquiv c L (⟨k,hkIR⟩,-w)) true < phiIdx (irEquiv c L (⟨k,hkIR⟩,-w)) false then 1 else -1)
    have hEval (Y : Alg (irDim c L)) :
        scale * (basis _).coord u (Q Y) = nativeSourceProbe c L k (-w) (-w) Y := by
      rw [← hProj Y, hProbe]
      rfl
    have hScaled := (hSum u).2.mul_left scale
    change HasSum (fun t => scale * (basis _).coord u (Q
      (nativeSuccessorPairedJetWord c L (T L) a (labels.colors 1 t) (dirs t) (U L t))))
      (scale * (basis _).coord u (Q (A j L))) at hScaled
    simpa only [hEval] using hScaled
  have hSym : ∀ᶠ L : ℝ in atTop, (finiteLocalValues c L (A j L)).nu (-w) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hT.eventually_ge_atTop 1, hUV i g hSmall₃ w]
      with L hL hSide hSeed
    obtain ⟨H, hSeed⟩ := hSeed
    have hPhase (k : ℕ) : packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (A k L) =
        (Complex.I * ((w : ℤ) : ℂ)) • A k L := by
      induction k with
      | zero =>
        exact quarterTurn_sourcePotential_zero_of_uvInteractionLimit _ _ _ _
          (packet7InitialRadius_pos D) hL w hSeed
      | succ k ih =>
        have hSucc : A (k+1) L = nativeReceivingTransfer D g L k (A k L) :=
          nativeSourcePotential_succ_eq_transfer _ _ _ _ _ _ _ _ _
        rw [hSucc, hTurn i g hSmall₂ L hL hSide k, ih, map_smul]
    exact finiteLocalValues_nu_neg_eq_zero_of_quarterTurn (packet7InitialRadius_pos D) hL w (hPhase j)
  have hδ₁ := hDiff (-1,0) (by simp [corners])
  have hδ₂ := hDiff (0,-1) (by simp [corners])
  have hδ₃ := hDiff (-1,-1) (by simp [corners])
  have hRaw : Tendsto (read (0,0)) atTop (𝓝 0) := by
    have h := ((hδ₁.add hδ₂).add hδ₃).div_const (4 : ℂ)
    rw [zero_add, zero_add, zero_div] at h
    refine h.congr' (hSym.mono fun L hL => ?_)
    change (twoPointKernel c L (A j L) (0,0) (-w) + twoPointKernel c L (A j L) (-1,0) (-w) +
      twoPointKernel c L (A j L) (0,-1) (-w) + twoPointKernel c L (A j L) (-1,-1) (-w)) / 4 = 0 at hL
    simp only [read, nativeSourceProbe_eq_twoPointKernel]
    linear_combination -hL
  simpa only [read, A, nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul, mul_zero]
    using hRaw.const_mul (nativeDivisor D g j)⁻¹

end TiltedIsing.Impl.Reference.Packet7R1
