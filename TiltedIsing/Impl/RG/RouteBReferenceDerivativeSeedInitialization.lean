-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedTrack
public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeBareSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedLocalMass
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedOrderTie
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput

/-! # Depth-zero receiving data for the derivative-labelled native track -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
  TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem derivativeSeedTrack_compare_from_bare
    (D : AdaptedInfraredCutoffData) (g : ℂ) (t κ ρ : ℝ) (ht : 0 < t)
    (A : {T : ℝ // 1 ≤ T} → (v : Packet9RouteBBareSeedIndex) → VM v.1.val 0)
    (B : (v : Packet9RouteBBareSeedIndex) → VM v.1.val 0)
    (h : Tendsto (fun L : ℝ => if hL : 1 ≤ t*L then
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      ∑' v : Packet9RouteBBareSeedIndex, ENNReal.ofReal (ρ^v.1.val) *
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A ⟨t*L,hL⟩ v - B v).variation
      else 0) atTop (𝓝 0)) :
    let base := packet9RouteBDerivativeSeedBase
    let side (L : ℝ) : {p : ℝ // 1 ≤ p} := ⟨max 1 (t*L),le_max_left _ _⟩
    let u (L : ℝ) := packet9RouteBDerivativeSeedWords D g (A (side L))
    let v := packet9RouteBDerivativeSeedWords D g B
    Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (t*L) κ ρ 1 1
      (base.2.directions 0) (u L 0 - v 0)) atTop (𝓝 0) := by
  intro base side u v
  refine h.congr' ((tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1 |>.mono fun L hL => ?_)
  change 1 ≤ t*L at hL
  rw [dite_eq_left hL]
  let : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
  have he : side L = ⟨t*L,hL⟩ := Subtype.ext (max_eq_right hL)
  have hm := packet9RouteB_derivativeSeedTrack_mass_sub D g (t*L) κ ρ
    (zero_lt_one.trans_le hL) (A (side L)) B
  unfold u v
  exact (congrArg (fun S => ∑' p : Packet9RouteBBareSeedIndex, ENNReal.ofReal (ρ^p.1.val) *
    ∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A S p - B p).variation) he.symm).trans hm.symm

private theorem derivativeSeedTrack_read_from_bare
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (hT : 0 < packet7InitialRadius D / 2 * L)
    (A : (v : Packet9RouteBBareSeedIndex) → VM v.1.val 0) (x : ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    letI : Fact (0 < T) := ⟨hT⟩
    let base := packet9RouteBDerivativeSeedBase
    let u := packet9RouteBDerivativeSeedWords D g A
    let bare (p : Packet9RouteBBareSeedIndex) := nativeCenteredPairedWord c L T a p.2.2 (A p)
    let atoms (l : NativePositionLocalLabel 0) :=
      nativeSuccessorPairedJetWord (m := 0) c L T a (nativePositionLocalWordLabels.colors 0 l)
        (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      HasSum (fun l => read (Sum.elim bare atoms l)) x →
      HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 u l)) x := by
  intro c T a base u bare atoms read h
  let : Fact (0 < T) := ⟨hT⟩
  refine h.congr_fun ?_
  intro l
  cases l with
  | inl p =>
    exact congrArg read (nativeOrdinaryPairedJetWord_nil c L T a p.2.2 (A p))
  | inr l =>
    dsimp only [Sum.elim_inr, atoms, nativePositionTorusTrackRow, nativePositionTrackLabels, base,
      u, packet9RouteBDerivativeSeedWords, nativePositionSumWords, Fin.cases_zero,
      packet9RouteBDerivativeSeedBase, nativePositionSumWordLabels]
    rfl

private theorem derivativeSeedTrack_planeMass (D : AdaptedInfraredCutoffData) (g : ℂ)
    (κ ρ : ℝ) (B : (v : Packet9RouteBBareSeedIndex) → VM v.1.val 0) :
    let base := packet9RouteBDerivativeSeedBase
    let v := packet9RouteBDerivativeSeedWords D g B
    nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (v 0) =
      (∑' p : Packet9RouteBBareSeedIndex, ENNReal.ofReal (ρ^p.1.val) *
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(B p).variation) +
      4 * ENNReal.ofReal (ρ^2) * ‖(nativeDivisor D g 0)⁻¹ * nativeStepRatio D g 0‖ₑ := by
  intro base v
  let f (l : Packet9RouteBBareSeedIndex ⊕ NativePositionLocalLabel 0) := base.2.degree 0 l
  let mass (l : Packet9RouteBBareSeedIndex ⊕ NativePositionLocalLabel 0) :=
    ENNReal.ofReal (ρ^f l) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂(v 0 l).variation
  simp only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
  change (∑' l, mass l) = _
  rw [Summable.tsum_sum (f := mass) ENNReal.summable ENNReal.summable]
  apply congrArg₂ (· + ·)
  · rfl
  · have hLocal := packet9RouteB_derivativeSeedLocalAtoms_planeMass D g κ ρ
    simp only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul] at hLocal
    exact hLocal

/-- The same derivative-labelled carrier gives the initial masked rows
and weighted comparison of the native ordinary track. Its plane bare
orders sum to the prepared pinned seed in each ordinary word. -/
theorem packet9RouteB_selectedDerivativeSeed_initialization
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d →
      let base := packet9RouteBDerivativeSeedBase
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      ∃ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
        (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
          let mask := nativeReceivingLowModeProjection c L 0
          (∀ X, read (mask X) = read X) →
          HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
            (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
          (base.2.directions 0) (u L 0 - v 0)) atTop (𝓝 0) ∧
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (v 0) ≤
          ENNReal.ofReal (C * ‖g‖) ∧
        (∀ l : NativePositionLocalLabel 0,
          v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
        ∀ (F : RouteBReferenceOrders), F.PinnedViaUV D →
          (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ v 0 l = 0) ∧
          ∀ (a : Fin 3 → Fin 2 → ℂ) (hfin) f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
            HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g a F hfin) f 0
                (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E) := by
  obtain ⟨κ,hκ,Hseed⟩ := packet9RouteB_selectedDerivativeSeed_read_and_comparison P
  refine ⟨κ/2,half_pos hκ,?_⟩
  intro ρ hρ
  obtain ⟨d,C,hd,hC,U,V,hCut,hVol,H⟩ := Hseed ρ hρ
  obtain ⟨dZ,CZ,hdZ,hCZ,HZ⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min d dZ,C + 8*ρ^2*CZ,lt_min hd hdZ,by positivity,?_⟩
  intro i g hg base D c T
  have hg' : ‖(g : ℂ)‖ < min d dZ := by simpa only [Complex.norm_real] using hg
  obtain ⟨⟨hBare,hComp⟩,hRows⟩ := H i (g : ℂ) (hg'.trans_le (min_le_left _ _))
  have hz := HZ i (g : ℂ) (hg'.trans_le (min_le_right _ _))
  let t := c/2
  let w : Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ) :=
    ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let side (L : ℝ) : {p : ℝ // 1 ≤ p} := ⟨max 1 (T L),le_max_left _ _⟩
  let z := nativeStepRatio D g 0
  let γ : ℂ := (g : ℂ) / (packet7C3Parameters D).discriminant
  let A₀ (T : {p : ℝ // 1 ≤ p}) (v : Packet9RouteBBareSeedIndex) : VM v.1.val 0 := nativeCenteredZeroMeasure z γ
    (fun f hf β r => U f hf β w T r) (fun _ => 0) (.inl v)
  let A (L : ℝ) := A₀ (side L)
  let B (v : Packet9RouteBBareSeedIndex) : VM v.1.val 0 := nativeCenteredZeroMeasure z γ
    (fun f hf β r => V f hf β w r) (fun _ => 0) (.inl v)
  let u (L : ℝ) := packet9RouteBDerivativeSeedWords D g (A L)
  let v := packet9RouteBDerivativeSeedWords D g B
  have ht : 0 < t := packet7C3PositionScale_pos D
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L :=
    (tendsto_id.const_mul_atTop ht).eventually_ge_atTop _
  refine ⟨u,v,?_,?_,?_,fun _ => rfl,?_⟩
  · filter_upwards [hSide] with L hL hT read mask hmask
    have hpos : 0 < L := pos_of_mul_pos_right hT ht.le
    have he : side L = ⟨T L,hL⟩ := Subtype.ext (max_eq_right hL)
    have hRead := derivativeSeedTrack_read_from_bare D (g : ℂ) L hT
      (A₀ ⟨T L,hL⟩) _ read (hRows L hpos hL read hmask)
    have hA : A₀ ⟨T L,hL⟩ = A L := (congrArg A₀ he).symm
    let statement (W : NativePositionWords base.2) := HasSum
      (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 W l))
      (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))
    have hEq := congrArg (packet9RouteBDerivativeSeedWords D (g : ℂ)) hA
    exact (congrArg statement hEq).mp hRead
  · exact derivativeSeedTrack_compare_from_bare D (g : ℂ) t (κ/2) ρ ht A₀ B hComp
  · have hInv : ‖(nativeDivisor D (g : ℂ) 0)⁻¹‖ ≤ 2 := by
      rw [nativeDivisor_eq_one_add_stepRatio, norm_inv, inv_le_iff_one_le_mul₀]
      · linarith [(norm_one_add_bounds hz.2.1).1]
      · linarith [(norm_one_add_bounds hz.2.1).1]
    have hK : ‖(nativeDivisor D (g : ℂ) 0)⁻¹ * nativeStepRatio D (g : ℂ) 0‖ₑ ≤
        ENNReal.ofReal (2*(CZ*‖g‖)) := by
      rw [← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hInv
        (by simpa only [Complex.norm_real] using hz.1) (norm_nonneg _) (by norm_num))
    have hMass := derivativeSeedTrack_planeMass D (g : ℂ) (κ/2) ρ B
    change _ ≤ _
    refine hMass.trans_le ((add_le_add hBare (mul_le_mul' le_rfl hK)).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
    · congr 1
      rw [Complex.norm_real]
      ring
    · positivity
  · intro F hF
    have hEq (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
        V f hf β w r = F f 0 hf Fin.elim0 β r :=
      packet9RouteB_derivativeSeedOrdinaryOrder_eq_of_cutoffLimits D F hF hf β r
        (fun T => U f hf β w T r) (V f hf β w r)
        (fun T => hCut f hf β w T ⟨1,by norm_num⟩ r) (hVol f hf β w r)
    constructor
    · intro l
      cases l with
      | inl p =>
        change PlaneFlavourNeutral D p.2.2 ∨ B p = 0
        by_cases hp : PlaneFlavourNeutral D p.2.2
        · exact Or.inl hp
        · obtain ⟨ω,hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral D p.2.2 hp
          right
          change ((1+z)⁻¹ ^ (p.1.val/2) * γ^(p.2.1+1)) • V p.1.val p.1.property.1 p.2.2 w
            (p.2.1+1) = 0
          rw [hEq, RouteBReferenceOrders.neutral_of_pinnedViaUV hF p.1.val 0 p.1.property.1
            Fin.elim0 p.2.2 ω hω, smul_zero]
      | inr p => exact packet9RouteB_derivativeSeedLocalAtoms_neutral D g p
    · intro a hfin f hf he β E
      refine (packet9RouteB_derivativeOrdinaryBareSeed_hasSum D g a F hfin hF hf he β E).congr_fun ?_
      intro r
      change (((1+z)⁻¹ ^ (f/2) * γ^(r+1)) • V f hf β w (r+1)) E =
        (((1+z)⁻¹ ^ (f/2) * γ^(r+1)) • F f 0 hf Fin.elim0 β (r+1)) E
      rw [hEq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
