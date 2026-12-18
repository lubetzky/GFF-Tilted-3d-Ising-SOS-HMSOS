-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletWinding
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTail
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import Mathlib.Tactic

/-! # Weighted fast rows on the physical support of the sampled UV series -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical ENNReal

/-- The positive mass of the image fibre over a sampled quotient displacement. -/
@[expose] noncomputable def hmsosSampledUVImageMass (Γ : AddSubgroup HexCoord)
    (f : HexCoord → ℝ) (q : HexCoord ⧸ Γ) : ℝ≥0∞ :=
  ∑' γ : Γ, ENNReal.ofReal (f (infraredTorusImageEquiv Γ (q, γ)))

private theorem sampledUVImageMass_tsum (Γ : AddSubgroup HexCoord) (f : HexCoord → ℝ) :
    (∑' q, hmsosSampledUVImageMass Γ f q) = ∑' x, ENNReal.ofReal (f x) := by
  unfold hmsosSampledUVImageMass
  rw [← ENNReal.tsum_prod]
  exact (infraredTorusImageEquiv Γ).tsum_eq (fun x => ENNReal.ofReal (f x))

/-- Periodize the common positive weighted fast envelope on the actual
mode lattice, then put it on the original black and white quotient sites.
The orientation-2 offset is absorbed in the white Fourier coordinate.
The row is symmetric and uses the same white-minus-black displacement
at either endpoint (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVFastEdge {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (T : RGTorusShape)
    (x z : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  let e := torusFirstStepModeQuotientEquiv T
  let o := (honeycombOffset 2 : HexCoord ⧸ rgPeriodLattice T.basis)
  let g := hmsosSampledUVImageMass (torusFirstStepModePeriodLattice T)
    (fun v => firstIntegrationTreeSpatialWeight C.rowExponent v * K.envelope v)
  if x.2 then
    if z.2 then 0 else g (e (z.1 - o) - e x.1)
  else
    if z.2 then g (e (x.1 - o) - e z.1) else 0

theorem hmsosSampledUVFastEdge_symm {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (T : RGTorusShape)
    (x z : QuotientHexVertex (rgPeriodLattice T.basis)) :
    hmsosSampledUVFastEdge K T x z = hmsosSampledUVFastEdge K T z x := by
  rcases x with ⟨x, b⟩
  rcases z with ⟨z, c⟩
  cases b <;> cases c <;> rfl

/-- The same weighted fast envelope bounds each complete physical row.
The bound is independent of the weight in the class, twist, site, and
torus. The change of variables sums each opposite-colour site once. -/
theorem hmsosSampledUVFastEdge_row_le {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (T : RGTorusShape)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' z, hmsosSampledUVFastEdge K T x z) ≤ ENNReal.ofReal C.rowMass := by
  let e := torusFirstStepModeQuotientEquiv T
  let o := (honeycombOffset 2 : HexCoord ⧸ rgPeriodLattice T.basis)
  let f (v : HexCoord) := firstIntegrationTreeSpatialWeight C.rowExponent v * K.envelope v
  let g := hmsosSampledUVImageMass (torusFirstStepModePeriodLattice T) f
  have hg : (∑' q, g q) ≤ ENNReal.ofReal C.rowMass := by
    rw [sampledUVImageMass_tsum, ← ENNReal.ofReal_tsum_of_nonneg
      (f := f) (fun v => mul_nonneg (Real.exp_pos _).le (K.envelope_nonneg v))
      K.envelope_summable]
    exact ENNReal.ofReal_le_ofReal K.envelope_mass
  rcases x with ⟨b, color⟩
  change (∑' z : (HexCoord ⧸ rgPeriodLattice T.basis) × Bool, _) ≤ _
  rw [ENNReal.tsum_prod (f := fun z c => hmsosSampledUVFastEdge K T (b, color) (z, c)),
    ENNReal.tsum_comm]
  cases color
  · have h : ∀ z : HexCoord ⧸ rgPeriodLattice T.basis,
        hmsosSampledUVFastEdge K T (b, false) (z, true) = g (e (b - o) - e z) := fun z => rfl
    rw [tsum_fintype]
    simp only [Fintype.sum_bool, h, show ∀ z : HexCoord ⧸ rgPeriodLattice T.basis,
      hmsosSampledUVFastEdge K T (b, false) (z, false) = 0 from fun _ => rfl, tsum_zero, add_zero]
    exact ((e.toEquiv.trans (Equiv.subLeft (e (b - o)))).tsum_eq g).trans_le hg
  · have h : ∀ z : HexCoord ⧸ rgPeriodLattice T.basis,
        hmsosSampledUVFastEdge K T (b, true) (z, false) = g (e (z - o) - e b) := fun z => rfl
    rw [tsum_fintype]
    simp only [Fintype.sum_bool, h, show ∀ z : HexCoord ⧸ rgPeriodLattice T.basis,
      hmsosSampledUVFastEdge K T (b, true) (z, true) = 0 from fun _ => rfl, tsum_zero, zero_add]
    exact (((Equiv.subRight o).trans e.toEquiv).trans (Equiv.subRight (e b))).tsum_eq g |>.trans_le hg

/-- The positive weighted edge dominates the actual moving fast
covariance in the sampled Grassmann integral. The only identification is
of the moving member's fast spatial line with the family data. Gauge
factors have unit norm, including at singular twists. -/
theorem hmsosSampledUVSiteCovariance_le_fastEdge {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (m : ι) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement F z x)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    ENNReal.ofReal ‖hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
      (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T w)‖ ≤
      hmsosSampledUVFastEdge K T (torusFirstStepBlackSite T b, true)
        (torusFirstStepWhiteSite T w, false) := by
  let Γ := torusFirstStepModePeriodLattice T
  let e := torusFirstStepModeQuotientEquiv T
  let q := w - b
  let l := infraredTorusImageEquiv Γ (q, 0)
  let f (x : HexCoord) := firstIntegrationTreeSpatialWeight C.rowExponent x * K.envelope x
  have hq : (l : HexCoord ⧸ Γ) = w - b := infraredTorusImageEquiv_quotient Γ q 0
  have hnorm : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hcov := congrArg norm (hmsosSampledUVSiteCovariance_eq_localImage T y F z b w l hq)
  simp only [norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm, hnorm,
    inv_one, mul_one, one_mul] at hcov
  rw [hcov]
  have hk : hmsosSampledUVFastEdge K T (torusFirstStepBlackSite T b, true)
      (torusFirstStepWhiteSite T w, false) = hmsosSampledUVImageMass Γ f q := by
    simp only [hmsosSampledUVFastEdge, Bool.false_eq_true, ite_false, ite_true,
      torusFirstStepBlackSite, torusFirstStepWhiteSite]
    change hmsosSampledUVImageMass Γ f
      (e (e.symm w + (honeycombOffset 2 : HexCoord ⧸ rgPeriodLattice T.basis) -
        (honeycombOffset 2 : HexCoord ⧸ rgPeriodLattice T.basis)) - e (e.symm b)) = _
    rw [add_sub_cancel_right, e.apply_symm_apply, e.apply_symm_apply]
  rw [hk]
  let τ := ((torusFirstStepOrientationCharacter y)⁻¹).compAddMonoidHom Γ.subtype
  let u (γ : Γ) := f (l + γ.val)
  have hu : Summable u := K.envelope_summable.comp_injective
    (fun a b h => Subtype.ext (add_left_cancel (a := l) h))
  have hu₀ (γ : Γ) : 0 ≤ u γ := mul_nonneg (Real.exp_pos _).le (K.envelope_nonneg _)
  have hterm (γ : Γ) : ‖τ γ * dressedSourceFastSpatialMatrixElement F z (l + γ.val)‖ ≤ u γ := by
    have hτ : ‖τ γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
    rw [norm_mul, hτ, one_mul, ← hfast]
    exact (K.ordinary_le m _).trans (le_mul_of_one_le_left (K.envelope_nonneg _)
      (Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))))
  have hs := hu.of_nonneg_of_le (fun γ => norm_nonneg (τ γ *
    dressedSourceFastSpatialMatrixElement F z (l + γ.val))) hterm
  change ENNReal.ofReal ‖∑' γ : Γ, τ γ * dressedSourceFastSpatialMatrixElement F z
    (l + γ.val)‖ ≤ _
  refine (ENNReal.ofReal_le_ofReal ((norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum hterm hu))).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hu₀ hu]
  unfold hmsosSampledUVImageMass
  apply tsum_congr
  intro γ
  rw [infraredTorusImageEquiv_add]

/-- The size reserve and the source radius can be chosen using a common
row norm and free-edge slot cost. The input activity is the unsourced
interaction envelope. Its reserved rooted mass pays for the source
multipliers on interacting endpoints. The free-source part is paid
using the degree-three incidence bound, uniformly in the source set.
The proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVReservedRoots_of_interactionMass
    (G L u η : ℝ) (hG : 0 < G) (hL : 0 < L) (hu : 0 < u) (hη : 0 < η) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
      ∀ (T : RGTorusShape) (S : Finset (RGTorusEdgeOrbit T))
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ), (∀ j, ‖y j‖ = 1) →
      ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ r) →
      ∀ (k : QuotientHexVertex (rgPeriodLattice T.basis) →
        QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞),
        (∀ x, (∑' z, k x z) ≤ ENNReal.ofReal G) →
      ∀ (base : RGTorusPattern T → ℝ≥0∞),
        (∀ x, (∑' Q, if x ∈ rgTorusPatternSupport Q then
          base Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (u + 2 * η))
            (rgTorusPatternSupport Q) else 0) ≤ ENNReal.ofReal δ) →
      let activity := torusFirstTreesCombinedActivity (F := S) w y A
        (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * base Q) (ENNReal.ofReal L)
      ∀ x, firstTreePatternSeries torusFirstTreesInputSupport
        (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) *
          activity p) k x ≤ 1 := by
  let δ := min (1 / 4) (u / (32 * (G + 1)))
  let L' := Real.exp (2 * η) * L
  let B := 6 * L' * Real.exp (2 * u)
  let r := min (min 1 η) (δ / (B + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hu (by positivity))
  have hL' : 0 < L' := mul_pos (Real.exp_pos _) hL
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : 0 < r := lt_min (lt_min one_pos hη) (div_pos hδ (by positivity))
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrη : r ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hBr : B * r ≤ δ := by
    have hh := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (min_le_right (min 1 η) (δ / (B + 1)))
    nlinarith [hr.le]
  have hδ₁ : δ ≤ 1 / 4 := min_le_left _ _
  have hδ₂ : δ * (32 * (G + 1)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsm : 4 * (G * (δ + B * r) / u) ≤ 1 / 2 := by
    rw [mul_comm G, ← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith [mul_le_mul_of_nonneg_left hBr hG.le, mul_nonneg hδ.le hG.le]
  have hden : 0 < 1 - 4 * (G * (δ + B * r) / u) := by linarith
  have hratio : (δ + B * r) / (1 - 4 * (G * (δ + B * r) / u)) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  refine ⟨δ, r, hδ, hr, ?_⟩
  intro T S w y hy A hA k hk base hbase activity x
  let a (Q : RGTorusPattern T) := ENNReal.ofReal
    (Real.exp (η * (rgTorusPatternSupport Q).card)) *
      (ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * base Q)
  have hinteraction (z : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' Q, if z ∈ rgTorusPatternSupport Q then
        a Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport Q) else 0) ≤ ENNReal.ofReal δ := by
    refine (ENNReal.tsum_le_tsum fun Q => ?_).trans (hbase z)
    by_cases hz : z ∈ rgTorusPatternSupport Q
    · rw [ite_eq_left hz, ite_eq_left hz, firstTreeExpWeight_ofReal u hu.le,
        firstTreeExpWeight_ofReal (u + 2 * η) (by positivity)]
      let n : ℝ := (rgTorusPatternSupport Q).card
      have hm : ‖rgTorusPatternSourceMultiplier Q A‖ ≤ Real.exp (η * n) := by
        rw [rgTorusPatternSourceMultiplier, norm_prod]
        simp only [Complex.norm_exp]
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ ∑ _ ∈ Q.val, η := Finset.sum_le_sum fun e _ =>
            (Complex.re_le_norm _).trans ((hA e).trans hrη)
          _ ≤ η * n := by
            simp only [Finset.sum_const, nsmul_eq_mul, n, rgTorusPatternSupport_card, Nat.cast_mul,
              Nat.cast_ofNat]
            change (Q.val.card : ℝ) * η ≤ η * (2 * (Q.val.card : ℝ))
            nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) Q.val.card)]
      change ENNReal.ofReal (Real.exp (η * n)) *
        (ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * base Q) *
          ENNReal.ofReal (Real.exp (u * n)) ≤
        base Q * ENNReal.ofReal (Real.exp ((u + 2 * η) * n))
      calc
        _ ≤ ENNReal.ofReal (Real.exp (η * n)) * (ENNReal.ofReal (Real.exp (η * n)) * base Q) *
            ENNReal.ofReal (Real.exp (u * n)) := by gcongr
        _ = _ := by
          rw [show (u + 2 * η) * n = η * n + η * n + u * n by ring, Real.exp_add, Real.exp_add,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ac_rfl
    · simp [hz]
  have hactivity : (fun p : TorusFirstTreesInput T S =>
      ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) * activity p) =
      torusFirstTreesCombinedActivity w y A a (ENNReal.ofReal L') := by
    funext p
    cases p with
    | inl Q => rfl
    | inr e =>
      have hcard : (rgTorusEdgeOrbitSupport e.val).card = 2 := by
        have hw : (rgTorusEdgeWhiteEndpoint e.val).2 = false := by
          simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.val.1.2]
        have hne : e.val.1.val ≠ rgTorusEdgeWhiteEndpoint e.val := by
          intro h
          have hc := congrArg Prod.snd h
          simp [hw, e.val.1.2] at hc
        simp [rgTorusEdgeOrbitSupport, hne]
      simp only [activity, torusFirstTreesCombinedActivity, torusFirstTreesInputSupport, hcard,
        Nat.cast_ofNat, L', ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mul_comm η (2 : ℝ)]
  rw [hactivity]
  refine (torusFirstTrees_combinedRootedSeries_le_of_interactionRooted S w y hy A r hr.le hr₁
    (fun e _ => hA e) a k u hu (ENNReal.ofReal G) (ENNReal.ofReal δ) (ENNReal.ofReal L')
      hk hinteraction x).trans ?_
  have hnum : ENNReal.ofReal (δ + B * r) = ENNReal.ofReal δ +
      3 * (ENNReal.ofReal L' * ENNReal.ofReal (2 * r) * ENNReal.ofReal (Real.exp (2 * u))) := by
    rw [ENNReal.ofReal_add hδ.le (mul_nonneg hB.le hr.le)]
    dsimp only [B]
    rw [show 6 * L' * Real.exp (2 * u) * r = 3 * (L' * (2 * r) * Real.exp (2 * u)) by ring]
    simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul hL'.le, ENNReal.ofReal_mul (show 0 ≤ L' * (2 * r) by positivity),
      ENNReal.ofReal_ofNat]
  have hrat : ENNReal.ofReal ((δ + B * r) / (1 - 4 * (G * (δ + B * r) / u))) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hratio
  rw [ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_div_of_pos hu,
    ENNReal.ofReal_mul hG.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, hnum] at hrat
  exact hrat

/-- Dividing the planar radius by the support cardinality plus one
keeps the prescribed radius on the quotient, even if distinct source
labels project to the same edge. Both the real saturation profile and
every complex amplitude in that polydisc obey the same bound. -/
theorem hmsosSampledUVProjectSources_norm_le
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (r : ℝ) (hr : 0 ≤ r)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ r / (E.card + 1))
    (e : RGTorusEdgeOrbit T) :
    ‖torusFirstStepProjectSources T E A e‖ ≤ r := by
  unfold torusFirstStepProjectSources
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, r / ((E.card : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs
      · exact (norm_le_pi_norm A x).trans hA
      · simpa using (div_nonneg hr (by positivity) : 0 ≤ r / ((E.card : ℝ) + 1))
    _ = (E.card : ℝ) * (r / ((E.card : ℝ) + 1)) := by simp [nsmul_eq_mul]
    _ ≤ (E.card + 1 : ℝ) * (r / ((E.card : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (div_nonneg hr (by positivity))
    _ = r := by field_simp

/-- The weighted moving fast edge and a reserved interaction activity
supply the exceptional-row estimate directly. The polydisc and rooted
activity threshold are uniform before the source support, torus, weight
and twist. The remaining tuple input controls the absolute signed
coefficient in the chosen exterior coordinate, including the vacuum
coordinate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVMarkedExceptional_le_of_interactionMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {C : FirstStepFamilyConstants} (L u η : ℝ) (hL : 0 < L) (hu : 0 < u) (hη : 0 < η) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
      ∀ (E : Finset CoefficientRgEdge) {ι : Type*} (K : FirstStepFamilyData ι C)
        (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
        (y : Fin 3 → ℂ), (∀ j, ‖y j‖ = 1) →
      ∀ (P : PhysicalDispersionSetup) (U : Finset (Fin (2 * torusFirstStepSiteCount T)))
        (base : RGTorusPattern T → ℝ≥0∞),
        (∀ x, (∑' Q, if x ∈ rgTorusPatternSupport Q then
          base Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (u + 2 * η))
            (rgTorusPatternSupport Q) else 0) ≤ ENNReal.ofReal δ) →
      let ρ := r / ((E.card : ℝ) + 1)
      let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
      let R := torusFirstStepProjectSources T E (fun _ => (ρ : ℂ))
      let activity := torusFirstTreesCombinedActivity (F := S) K.weights y R
        (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q R‖ * base Q) (ENNReal.ofReal L)
      let k := fun x z => 2 * hmsosSampledUVFastEdge K T x z
      (∀ (n : ℕ) (p : Fin (n + 1) → TorusFirstTreesInput T S),
        ENNReal.ofReal (‖hmsosSampledUVTupleSource p R‖ *
          ‖hmsosSampledUVTupleCoefficient F β ξ T hT K.weights y P ⟨n,p⟩ U‖) ≤
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
          ((n + 1).factorial : ℝ≥0∞)) →
      ∀ (a : ℝ) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ →
        let Aₜ := torusFirstStepProjectSources T E A
        let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :=
          if ∃ v Q, i.2 v = Sum.inl Q ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize Q : ℝ) then
            (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
              hmsosSampledUVTupleCoefficient F β ξ T hT K.weights y P i U
          else 0
        Summable (fun i => ‖term i‖) ∧
          ‖∑' i, term i‖ ≤ Real.exp (-(2 * η * a * (T.scale : ℝ))) * (2 * (E.card : ℝ)) := by
  obtain ⟨δ, r, hδ, hr, hroot⟩ := hmsosSampledUVReservedRoots_of_interactionMass
    (2 * C.rowMass) L u η (by positivity [C.rowMass_pos]) hL hu hη
  refine ⟨δ, r, hδ, hr, ?_⟩
  intro E ι K β ξ T hT y hy P U base hbase ρ S R activity k htuple a A hA
  have hρ : 0 ≤ ρ := div_nonneg hr.le (by positivity)
  have hR : ∀ e, ‖R e‖ ≤ r := by
    apply hmsosSampledUVProjectSources_norm_le T E r hr.le _
    rw [pi_norm_le_iff_of_nonneg hρ]
    exact fun _ => by simp [Complex.norm_real, Real.norm_of_nonneg hρ]
  have hRow (x) : (∑' z, k x z) ≤ ENNReal.ofReal (2 * C.rowMass) := by
    simp only [k, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
      ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (hmsosSampledUVFastEdge_row_le K T x) bot_le
  have hsymm (x z) : k x z = k z x :=
    congrArg (fun value : ℝ≥0∞ => 2 * value) (hmsosSampledUVFastEdge_symm K T x z)
  simpa only [NNReal.coe_one, one_mul] using
    hmsosSampledUVMarkedExceptional_le_of_rootedReserve F β ξ T hT K.weights y P E ρ U
      activity k hsymm η hη.le 1 (hroot T S K.weights y hy R hR k hRow base hbase) htuple a A hA

end TiltedIsing.Impl.Transfer

end
