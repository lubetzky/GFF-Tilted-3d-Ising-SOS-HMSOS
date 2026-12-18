-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialSeedAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtFirst
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryCommonWordEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumLog
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtRawPrice
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The first ordinary preparation at physical and auxiliary periods -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The compensated seed gives one linear split cap at the first Taylor
step for both the physical period and all evaluation periods at least
one. The spatial reserve precedes the degree weight, and both histories
use the ratios of the fixed physical window. -/
theorem selectedFiniteWindowOrdinaryRowsAt_one_bothPeriods_withFibres_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ ρ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ ρ ≥ ρ₀,
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          let t := ENNReal.ofReal (C*|g|)
          ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
            (∑' p, envelopeActivity (2*ρ) 1 0 E p) ≤ ENNReal.ofReal (C*|g|) ∧
          ∀ (S : ℝ) (hS : 0 < S), 1 ≤ S →
            (∃ u v, FiniteWindowCompensatedSeedFibres w g S hS u ∧
              (∀ p, WordMassAt w κ 0 S hS u p ≤ E p) ∧
              RowsAt w g κ ρ 1 S hS t t v ∧ StagedOrdinaryAuxiliaryStep w g S hS 0 u v) ∧
            scalarPart (step w S 0 (zAt w g 0) (ordinary w g 0 S)) ≠ 0 ∧
            scalarPart (ordinary w g 1 S) = 0 := by
  classical
  obtain ⟨b₀,Γ,κmax,F,hb₀,hΓ,hκmax,hF,Hcut⟩ :=
    selectedFiniteWindowOrdinaryCutAt_mass_le_of_wordPrice P
  obtain ⟨dv,hdv,Hvac⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable_of_period_ge_one P
  let θ := 2*(b₀/Γ)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨κs,hκs,Hseed⟩ := selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres P
  let ρ₀ := max 1 (4*Real.sqrt Γ)
  refine ⟨min κs κmax,lt_min hκs hκmax,ρ₀,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro κ hκRange ρ hρ₀
  have hκ := hκRange.1
  have hκs' : κ ≤ κs := hκRange.2.trans (min_le_left ..)
  have hκmax' : κ ≤ κmax := hκRange.2.trans (min_le_right ..)
  have hρ₁ : 1 ≤ ρ := (le_max_left ..).trans hρ₀
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hReserve : 4*Real.sqrt Γ ≤ ρ := (le_max_right ..).trans hρ₀
  have hGram : Γ ≤ ρ^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith [Real.sqrt_nonneg Γ]) _
  obtain ⟨Cs,ds,hCs,hds,Hseed⟩ := Hseed (2*ρ) (by linarith)
  obtain ⟨Z,dz,hZ,hdz,Hz⟩ := selectedFiniteWindow_zAt_one_eventually_le_linear P
  let d := min ds (min dz (min dv (1/(4*(1+θ)*Cs))))
  have hd : 0 < d := lt_min hds (lt_min hdz (lt_min hdv (by positivity)))
  let K := (1+F*ENNReal.ofReal θ)*2*ENNReal.ofReal Cs
  let Kb := 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * K
  let Ka := (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
    (240*K + ENNReal.ofReal (ρ^2)*(2*ENNReal.ofReal Z))
  have hKb : Kb < ⊤ := by dsimp only [Kb, K]; finiteness
  have hKa : Ka < ⊤ := by dsimp only [Ka, K]; finiteness
  let C := 1 + Cs + Kb.toReal + Ka.toReal
  have hC : 0 < C := by positivity
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg
  have hCold := (lt_div_iff₀ (by positivity : 0 < 4*(1+θ)*Cs)).mp
    (hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgθ := mul_nonneg hθ.le (mul_nonneg hCs.le (abs_nonneg g))
  have hSmall₁ : 2*(Cs*|g|) ≤ 1 := by nlinarith only [hCold,hgθ]
  have hSmallθ : θ*(2*(Cs*|g|)) ≤ 1/2 := by
    nlinarith only [hCold,mul_nonneg hCs.le (abs_nonneg g)]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), one_div]
  let x := ENNReal.ofReal (Cs*|g|)
  have hx : 2*x ≤ 1 := by
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hSmall₁
  have hxθ : ENNReal.ofReal θ * (2*x) ≤ 2⁻¹ := by
    rw [hHalf,h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hθ.le]
    exact ENNReal.ofReal_le_ofReal hSmallθ
  obtain ⟨E,hE,hAct,Hrows⟩ := Hseed i g (hg.trans_le (min_le_left _ _))
  have Hratio := Hz i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have Hlog := Hvac i g
    (hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  filter_upwards [Hrows,Hratio,Hlog,eventually_ge_atTop (1:ℝ)] with L hR hZp hLog hL₁
  intro hL
  filter_upwards [hR hL,hZp hL,hLog hL] with M hR hZp hLog
  intro w t
  have hPrice : (∑' p, envelopeActivity (2*ρ) 1 0 E p) ≤ t := by
    refine hAct.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [ENNReal.toReal_nonneg (a := Ka), ENNReal.toReal_nonneg (a := Kb)]) (abs_nonneg g)
  refine ⟨E,hE,hPrice,?_⟩
  intro S hS hS₁
  let D := packet7C3SelectedChart P i
  let T := packet7InitialRadius D/2*S
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hS
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < ((2:ℝ)^(0:ℕ))⁻¹*T) := ⟨by simpa using hT⟩
  obtain ⟨v,hSeedFibre,hWord,_,hRead⟩ := hR.2 S hS
  let U := finiteWindowOrdinaryAsPlaneWords v
  have hWord' (p : PlaneInputIndex) : torusReceivingWordMass T κ 0 U p ≤ E p := by
    refine le_trans ?_ (hWord p)
    rcases p with ⟨f,m,β,col⟩
    by_cases hSlots : Nonempty (Slots f m)
    · letI : Nonempty (Slots f m) := hSlots
      exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono _
        hκs' _
    · have hf : f = 0 := by
        by_contra hn
        exact hSlots ⟨.inl ⟨0,Nat.pos_of_ne_zero hn⟩⟩
      have hm : m = 0 := by
        by_contra hn
        exact hSlots ⟨.inr ⟨0,Nat.pos_of_ne_zero hn⟩⟩
      subst f
      subst m
      unfold WordMassAt torusReceivingWordMass referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
      simp [U, referenceUV_steinerWeight, steinerLength_empty_eq_zero]
  have hFull := Hcut i g L hL M S hS κ ρ (2*ρ) 0 hκ.le hκmax'
    hR.1 (by simpa using hS₁) hρ.le (by positivity) (by linarith)
    (by simpa using hGram) (by linarith) U E hE hWord'
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans hxθ)
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let Kc (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
  let dirs (k : I) := (Kc k).directions (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
  let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D (zAt w g 0) 0 S) U k.2
  let R := ((2:ℝ)^(0:ℕ))⁻¹
  let raw := nativeJetFamilyMass (fun k => (Kc k).degree) T κ ρ R R dirs ν
  let A₀ := 2*(∑' p, envelopeActivity (2*ρ) 1 0 E p)
  have hA₀ : A₀ ≤ 2*x := mul_le_mul' le_rfl hAct
  have hAct' : (∑' p, envelopeActivity (2*ρ) 1 0 E p) ≤ A₀ :=
    le_mul_of_one_le_left' (by norm_num)
  have hRaw : raw ≤ K*ENNReal.ofReal |g| := by
    refine (show raw ≤ A₀ + F*ENNReal.ofReal θ*A₀^2 from by
      exact (show raw ≤ _ from hFull.2).trans (add_le_add hAct' le_rfl)).trans ?_
    have hSq : A₀^2 ≤ A₀ := by
      rw [pow_two]
      exact (mul_le_mul' (hA₀.trans hx) le_rfl).trans_eq (one_mul _)
    calc
      _ ≤ A₀ + F*ENNReal.ofReal θ*A₀ := add_le_add le_rfl (mul_le_mul' le_rfl hSq)
      _ = (1+F*ENNReal.ofReal θ)*A₀ := by rw [add_mul,one_mul]
      _ ≤ (1+F*ENNReal.ofReal θ)*(2*x) := mul_le_mul' le_rfl hA₀
      _ = K*ENNReal.ofReal |g| := by
        rw [show x = ENNReal.ofReal Cs * ENNReal.ofReal |g| from ENNReal.ofReal_mul hCs.le]
        simp only [K,mul_assoc]
  have hRawFin := hRaw.trans_lt (by dsimp only [K]; finiteness)
  have hDiv : ‖(1+zAt w g 1)⁻¹‖ ≤ 2 := hZp.2.trans (by norm_num)
  have hInv : ‖(1+zAt w g 1)⁻¹‖ₑ ≤ 2 := by
    rw [← ofReal_norm,h2]
    exact ENNReal.ofReal_le_ofReal hDiv
  have hZnorm : ‖zAt w g 1‖ₑ ≤ ENNReal.ofReal Z * ENNReal.ofReal |g| := by
    rw [← ofReal_norm,← ENNReal.ofReal_mul hZ.le]
    exact ENNReal.ofReal_le_ofReal hZp.1
  have hFactor : max 1 (72*‖(1+zAt w g 1)⁻¹‖ₑ + 24*‖(1+zAt w g 1)⁻¹ ^ (2:ℕ)‖ₑ) ≤ 240 := by
    rw [enorm_pow,max_le_iff]
    exact ⟨by norm_num,(add_le_add (mul_le_mul' le_rfl hInv)
      (mul_le_mul' le_rfl (pow_le_pow_left' hInv 2))).trans (by norm_num)⟩
  have hB : 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * raw ≤ t := by
    refine (mul_le_mul' le_rfl hRaw).trans ?_
    rw [← mul_assoc]
    change Kb * ENNReal.ofReal |g| ≤ t
    rw [← ENNReal.ofReal_toReal hKb.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [hCs.le,ENNReal.toReal_nonneg (a := Ka)]) (abs_nonneg g))
  have hAtom : (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
      (max 1 (72*‖(1+zAt w g 1)⁻¹‖ₑ + 24*‖(1+zAt w g 1)⁻¹ ^ (2:ℕ)‖ₑ)*raw +
        ENNReal.ofReal (ρ^2)*(‖(1+zAt w g 1)⁻¹‖ₑ*‖zAt w g 1‖ₑ)) ≤
      Ka * ENNReal.ofReal |g| := by
    have h := mul_le_mul' (le_refl (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞))
      (add_le_add (mul_le_mul' hFactor hRaw)
        (mul_le_mul' (le_refl (ENNReal.ofReal (ρ^2))) (mul_le_mul' hInv hZnorm)))
    simpa only [Ka,add_mul,mul_assoc] using h
  have hKa' : Ka * ENNReal.ofReal |g| ≤ t := by
    rw [← ENNReal.ofReal_toReal hKa.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [hCs.le,ENNReal.toReal_nonneg (a := Kb)]) (abs_nonneg g))
  have hA := hAtom.trans hKa'
  have hFin (y : SelectedScalarInputWord) :
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation := by
    let : Nonempty (Slots y.1.val 0) := ⟨.inl ⟨0,y.1.property.2⟩⟩
    refine ⟨lt_of_le_of_lt ?_ ((hWord' ⟨y.1.val,0,y.2,Fin.elim0⟩).trans_lt (hE _))⟩
    rw [← lintegral_one]
    exact lintegral_mono fun p => referenceUV_torusSteinerWeight_one_le _ _ hκ.le _
  obtain ⟨⟨v',hv',hFibre⟩,hNonzero,hScalar⟩ :=
    rowsAt_succ_with_fibres_of_fullCutMass w hL₁ g S hS 0 κ ρ hκ hρ v hFin
    hRead (finiteWindowOrdinary_zero_scalarPart w g S) (hLog S hS₁) hRawFin hDiv
  refine ⟨⟨v,v',hSeedFibre,hWord',?_,hFibre⟩,hNonzero,hScalar⟩
  exact ⟨hv'.1.trans (add_le_add hB hA), hv'.2.1.trans hB, hv'.2.2.1.trans hA, hv'.2.2.2⟩

/-- The first linear split cap at both periods. -/
theorem selectedFiniteWindowOrdinaryRowsAt_one_bothPeriods_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ ρ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ ρ ≥ ρ₀,
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          let t := ENNReal.ofReal (C*|g|)
          ∀ (S : ℝ) (hS : 0 < S), 1 ≤ S →
            (∃ v, RowsAt w g κ ρ 1 S hS t t v) ∧
            scalarPart (step w S 0 (zAt w g 0) (ordinary w g 0 S)) ≠ 0 ∧
            scalarPart (ordinary w g 1 S) = 0 := by
  obtain ⟨κ₀,hκ₀,ρ₀,hρ₀,H⟩ := selectedFiniteWindowOrdinaryRowsAt_one_bothPeriods_withFibres_le_linear P
  refine ⟨κ₀,hκ₀,ρ₀,hρ₀,?_⟩
  intro κ hκ ρ hρ
  obtain ⟨C,d,hC,hd,H⟩ := H κ hκ ρ hρ
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg
  exact (H i g hg).mono fun L hL pL => (hL pL).mono fun M hM => by
    obtain ⟨_,_,_,h⟩ := hM
    dsimp only
    intro S hS hLarge
    obtain ⟨⟨u,v,_,_,hv,_⟩,hVac,hScalar⟩ := h S hS hLarge
    exact ⟨⟨v,hv⟩,hVac,hScalar⟩

/-- The depth-one clause of the joint-stop row estimate has a single
auxiliary word envelope chosen before the evaluation period. -/
theorem selectedFiniteWindowOrdinaryRowsAt_one_withCommonEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ ρ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ ρ ≥ ρ₀,
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          let t := ENNReal.ofReal (C*|g|)
          (∃ v, RowsAt w g κ ρ 1 L hL t t v) ∧
          ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
            (∑' p, envelopeActivity ρ 1 1 E p) ≤ t ∧
            ∀ (S : ℝ) (hS : 0 < S), 1 ≤ S →
              ∃ v, RowsAt w g κ ρ 1 S hS t t v ∧ ∀ p, WordMassAt w κ 1 S hS v p ≤ E p := by
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  let n : ℝ := Fintype.card SelectedPlaneLeg
  have hnN : 1 ≤ Fintype.card SelectedPlaneLeg := Fintype.card_pos
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card SelectedPlaneLeg : ℝ)
    exact_mod_cast hnN
  obtain ⟨κ₀,hκ₀,ρ₀,hρ₀,H⟩ := selectedFiniteWindowOrdinaryRowsAt_one_bothPeriods_le_linear P
  refine ⟨κ₀,hκ₀,ρ₀,hρ₀,?_⟩
  intro κ hκ ρ hρ₀'
  have hρ := hρ₀.trans_le hρ₀'
  have ha : ρ ≤ 2*n*ρ := le_mul_of_one_le_left hρ.le (by linarith)
  obtain ⟨C,d,hC,hd,Hrows⟩ := H κ hκ (2*n*ρ) (hρ₀'.trans ha)
  refine ⟨4*C,d,by positivity,hd,?_⟩
  intro i g hg
  filter_upwards [Hrows i g hg,eventually_ge_atTop (1:ℝ)] with L hRows hLarge
  intro hL
  refine (hRows hL).mono fun M hRows => ?_
  let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
  let t := ENNReal.ofReal (C*|g|)
  let t' := ENNReal.ofReal ((4*C)*|g|)
  have hcap : t+t < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  obtain ⟨E,hE,hActivity,hPrice⟩ := rowsAt_commonWordEnvelope_of_degreeReserve ρ hρ 1 (t+t) hcap
  have ht : t ≤ t' := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg g))
  have hActivity' : 2*(t+t) = t' := by
    dsimp only [t,t']
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  refine ⟨?_,E,hE,hActivity.trans_eq hActivity',?_⟩
  · obtain ⟨v,hv⟩ := (hRows L hL hLarge).1
    exact ⟨v,rowsAt_mono_of_degree_and_caps w g κ ρ (2*n*ρ) L hL 1 hρ.le ha ht ht v hv⟩
  · intro S hS hLargeS
    obtain ⟨v,hv⟩ := (hRows S hS hLargeS).1
    exact ⟨v,rowsAt_mono_of_degree_and_caps w g κ ρ (2*n*ρ) S hS 1 hρ.le ha ht ht v hv,
      hPrice w g κ S hS t t v le_rfl hv⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
