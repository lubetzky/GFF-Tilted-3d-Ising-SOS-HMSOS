-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeTorusReconstruction
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import Mathlib.Tactic

/-! # Reconstruction of a pinned Taylor branch -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem taylorBranch_map_anchor {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (u : X → Fin (n + 1) → ℝ × ℝ)
    (hu : Measurable u) (hpin : ∀ x, u x 0 = 0) :
    ∀ᵐ x ∂(μ.map u).variation, x 0 = 0 := by
  apply ae_mono VectorMeasure.variation_map_le
  exact (ae_map_iff hu.aemeasurable (measurable_pi_apply 0 (measurableSet_singleton 0))).mpr
    (Filter.Eventually.of_forall hpin)

private theorem taylorBranch_anchor {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (u : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ))
    (hu : Measurable u) (hpin : ∀ x, u x 0 = 0)
    (k : ℕ) (m : (Fin (n + 1) → ℝ × ℝ) → ℝ) :
    ∀ᵐ x ∂(referencePlanar_p115_taylorJetMeasure k μ u m).variation, x 0 = 0 := by
  unfold referencePlanar_p115_taylorJetMeasure
  apply taylorBranch_map_anchor
  · exact measurable_snd.smul (hu.comp measurable_fst)
  · intro p
    change p.2 • u p.1 0 = 0
    rw [hpin, smul_zero]

/-- The coefficient of a coherent Taylor branch is summable in the
outgoing torus weight. The coherent positions are given in incoming shell
units and the displacement is measured in those same units. The estimate
applies to signed inputs and uses only the arity of this branch in the
sampling reserve. The bare quadratic branch uses `k = 1` and `p = 2`. -/
theorem nativeJetLatticeTaylorBranch_moment_le_of_coherent
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (T κ : ℝ)
    [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (infraredScale G.shell j • x) (infraredScale G.shell j • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤)
    (u : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ))
    (hu : Measurable u) (hpin : ∀ x, u x 0 = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions T 0 x)) + 1)
    (i : Fin (n + 1)) (k p : ℕ) (m : (Fin (n + 1) → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖^p) :
    let s := infraredScale G.shell j
    let J := (referencePlanar_p115_taylorJetMeasure k μ u m).map
      (fun y => (2*s)⁻¹ • y)
    (∑' y : RGAnchoredPositionTuple n,
      referenceUV_torusSteinerWeight (T/2) κ (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j J y‖ₑ) ≤
      (B^(n+1) * ENNReal.ofReal (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ))) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  intro s J
  let η := referencePlanar_p115_taylorJetMeasure k μ u m
  let e (y : Fin (n + 1) → ℝ × ℝ) := (2*s)⁻¹ • y
  let W (y : Fin (n + 1) → ℝ × ℝ) := referenceUV_torusSteinerWeight (T/2) κ (s • y)
  have he : Measurable e := Measurable.of_eval fun i => (measurable_pi_apply i).const_smul _
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hW : Measurable W :=
    (referenceUV_torusSteinerWeight_measurable (T/2) κ).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul _)
  have hW' (y : Fin (n + 1) → ℝ × ℝ) :
      W (e y) = referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) := by
    unfold W e
    rw [smul_smul, show s * (2*s)⁻¹ = 1/2 by field_simp [hs.ne']]
  have hη := nativeTaylorJet_coherent_halfRadius_moment_le
    T κ hκ 0 i μ u hu hpin hℓ k p m hm hMoment
  have hJ : (∫⁻ y, W y ∂J.variation) ≤
      ENNReal.ofReal (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ)) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
    change (∫⁻ y, W y ∂(η.map e).variation) ≤ _
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map hW he]
    simpa only [hW'] using hη
  have finiteJ : IsFiniteMeasure J.variation := by
    constructor
    have htotal : J.variation Set.univ ≤ ∫⁻ y, W y ∂J.variation := by
      rw [← lintegral_one]
      exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le (T/2) κ hκ.le (s • y)
    exact htotal.trans_lt (hJ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ))
  have hJpin : ∀ᵐ y ∂J.variation, y 0 = 0 := by
    change ∀ᵐ y ∂(η.map e).variation, y 0 = 0
    apply ae_mono VectorMeasure.variation_map_le
    apply (ae_map_iff he.aemeasurable (measurable_pi_apply 0 (measurableSet_singleton 0))).mpr
    filter_upwards [taylorBranch_anchor μ u hu hpin k m] with y hy
    change (2*s)⁻¹ • y 0 = 0
    rw [hy, smul_zero]
  exact (packet7C3NativePComposition_torusWeight_le G j n s (T/2) κ hκ.le B hrow J
    hJpin).trans ((mul_le_mul' le_rfl hJ).trans_eq (by rw [mul_assoc]))

/-- The coefficient of a coherent first-order branch is summable in the
outgoing torus weight. The coherent positions are given in incoming shell
units and the displacement is measured in those same units. The estimate
applies to signed inputs and uses only the arity of this branch in the
sampling reserve. In the one-source bilinear the source is ordered first. -/
theorem nativeJetLatticeTaylorBranch_weight_le_of_coherent
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (T κ : ℝ)
    [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (infraredScale G.shell j • x) (infraredScale G.shell j • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤)
    (u : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ))
    (hu : Measurable u) (hpin : ∀ x, u x 0 = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions T 0 x)) + 1)
    (i : Fin (n + 1)) (m : (Fin (n + 1) → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖) :
    let s := infraredScale G.shell j
    let J := (referencePlanar_p115_taylorJetMeasure 0 μ u m).map
      (fun y => (2*s)⁻¹ • y)
    (∑' y : RGAnchoredPositionTuple n,
      referenceUV_torusSteinerWeight (T/2) κ (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j J y‖ₑ) ≤
      (B^(n+1) * ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ))) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  have h := nativeJetLatticeTaylorBranch_moment_le_of_coherent G j n T κ hκ B hrow
    μ hμ u hu hpin hℓ i 0 1 m hm (by simpa only [pow_one] using hMoment)
  have hfac : (4 * ((6 : ℕ).factorial : ℝ) : ℝ) = 2880 := by
    norm_num [Nat.factorial_succ]
  simp only [Nat.reduceMul, Nat.reduceAdd, hfac] at h
  refine h.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Realize a signed lattice row as a measure on its chart positions. The
coefficient of an address is used before variation, including when several
addresses have the same chart position. -/
@[expose] noncomputable def nativeJetLatticeRowMeasure
    {I : Type*} {A : Type*} [MeasurableSpace A]
    (site : ℤ × ℤ → ℝ × ℝ) (address : A → I → ℤ × ℤ) (c : A → ℂ) :
    VectorMeasure (I → ℝ × ℝ) ℂ :=
  ((Measure.count : Measure A).withDensityᵥ c).map (fun a => site ∘ address a)

/-- The reconstructed measure is supported on the chart lattice. -/
theorem nativeJetLatticeRowMeasure_apply_eq_zero_of_disjoint
    {I A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (site : ℤ × ℤ → ℝ × ℝ) (address : A → I → ℤ × ℤ) (c : A → ℂ)
    (E : Set (I → ℝ × ℝ)) (hE : MeasurableSet E)
    (hdisj : Disjoint E (Set.range (fun z : I → ℤ × ℤ => site ∘ z))) :
    nativeJetLatticeRowMeasure site address c E = 0 := by
  unfold nativeJetLatticeRowMeasure
  rw [VectorMeasure.map_apply _ (measurable_of_countable _) hE]
  have hpre : (fun a : A => site ∘ address a) ⁻¹' E = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun a ha =>
      Set.disjoint_left.mp hdisj ha (Set.mem_range_self (address a))
  rw [hpre, VectorMeasure.empty]

/-- Taking the signed row difference commutes with realization on the chart
lattice. Absolute summability ensures both counting densities integrate. -/
theorem nativeJetLatticeRowMeasure_sub
    {I A : Type*} [MeasurableSpace A] [Countable A]
    (site : ℤ × ℤ → ℝ × ℝ) (address : A → I → ℤ × ℤ)
    (c d : A → ℂ) (hc : Integrable c Measure.count) (hd : Integrable d Measure.count) :
    nativeJetLatticeRowMeasure site address (c - d) =
      nativeJetLatticeRowMeasure site address c - nativeJetLatticeRowMeasure site address d := by
  let e (a : A) := site ∘ address a
  let M : Measure A := Measure.count
  change (VectorMeasure.mapGm e) (M.withDensityᵥ (c - d)) =
    (VectorMeasure.mapGm e) (M.withDensityᵥ c) - (VectorMeasure.mapGm e) (M.withDensityᵥ d)
  rw [withDensityᵥ_sub hc hd, map_sub]

/-- The counting estimate controls the variation of the reconstructed
signed lattice row in the chart weight. -/
theorem nativeJetLatticeRowMeasure_weight_le
    {I A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (site : ℤ × ℤ → ℝ × ℝ) (address : A → I → ℤ × ℤ) (c : A → ℂ)
    (W : (I → ℝ × ℝ) → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ x, W x ∂(nativeJetLatticeRowMeasure site address c).variation) ≤
      ∑' a, W (site ∘ address a) * ‖c a‖ₑ := by
  let e (a : A) := site ∘ address a
  have he : Measurable e := measurable_of_countable _
  unfold nativeJetLatticeRowMeasure
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hW he]
  refine (lintegral_mono' (referencePlanar_variation_withDensityᵥ_le Measure.count c)
    le_rfl).trans_eq ?_
  have hWe : Measurable (fun a => W (e a)) := hW.comp he
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) hWe,
    lintegral_count]
  exact tsum_congr fun _ => mul_comm _ _

/-- Every Taylor branch of at most four occurrences has one common
sampling cost. Higher-degree rows do not appear in this trim estimate. -/
theorem exists_nativeJetLatticeTaylorBranch_weight_le :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j n : ℕ) (_hn : n + 1 ≤ 4) (T κ : ℝ)
        [Fact (0 < T)] [Fact (0 < T/2)] (_hκ : 0 < κ) (_hcap : κ ≤ κ₀)
        (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
        (_hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤)
        (u : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ))
        (_hu : Measurable u) (_hpin : ∀ x, u x 0 = 0)
        (_hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) ≤
          referenceUV_steinerLength
            (Finset.univ.image (referenceUV_relativeTorusPositions T 0 x)) + 1)
        (i : Fin (n+1)) (m : (Fin (n+1) → ℝ × ℝ) → ℝ) (_hm : Measurable m)
        (_hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖),
        let s := infraredScale G.shell j
        let J := (referencePlanar_p115_taylorJetMeasure 0 μ u m).map (fun y => (2*s)⁻¹ • y)
        let c := packet7C3NativePComposition G j J
        let η := nativeJetLatticeRowMeasure (fun z => s • rgIntegerDisplacement z)
          (fun y : RGAnchoredPositionTuple n => y.val) c
        (∫⁻ x, referenceUV_torusSteinerWeight (T/2) κ x ∂η.variation) ≤
          (B * ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ))) *
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  obtain ⟨B, hB, κ₀, hκ₀, hrows⟩ := nativeUVC3_f54ScaledRow_bound
  let B₁ := max 1 B
  have hB₁ : B₁ ≠ ⊤ := (max_lt_iff.mpr ⟨ENNReal.one_lt_top, hB.lt_top⟩).ne
  refine ⟨κ₀, hκ₀, B₁^4, ENNReal.pow_ne_top hB₁, ?_⟩
  intro G j n hn T κ _ _ hκ hcap μ _ hμ u hu hpin hℓ i m hm hMoment
  have h := nativeJetLatticeTaylorBranch_weight_le_of_coherent G j n T κ hκ
    B (hrows G j κ hκ.le hcap) μ hμ u hu hpin hℓ i m hm hMoment
  have hp : B^(n+1) ≤ B₁^4 :=
    (pow_le_pow_left' (le_max_right 1 B) _).trans (pow_le_pow_right₀ (le_max_left 1 B) hn)
  intro s J c η
  refine (nativeJetLatticeRowMeasure_weight_le _ _ c _
    (referenceUV_torusSteinerWeight_measurable (T/2) κ)).trans ?_
  exact h.trans (mul_le_mul' (mul_le_mul' hp le_rfl) le_rfl)

/-- The ordinary two-derivative quadratic Taylor branch has one signed
 row at each pair of coordinate directions. Its norm costs only two
reconstruction legs and the two displacement moments. -/
theorem exists_nativeJetLatticeQuadraticBranch_weight_le :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (T κ : ℝ)
        [Fact (0 < T)] [Fact (0 < T/2)] (_hκ : 0 < κ) (_hcap : κ ≤ κ₀),
        ∃ u : (Fin 2 → ℝ × ℝ) → (Fin 2 → ℝ × ℝ), Measurable u ∧
          (∀ x, u x 0 = 0) ∧
          (∀ x i, referenceUV_toSquareTorus T (u x i) =
            referenceUV_relativeTorusPositions T 0 x i) ∧
          ∀ (μ : VectorMeasure (Fin 2 → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
            (_hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤)
            (a b : Fin 2),
            let s := infraredScale G.shell j
            let coord (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1,v.2]
            let m x := coord (u x 1) a * coord (u x 1) b
            let J := (referencePlanar_p115_taylorJetMeasure 1 μ u m).map
              (fun y => (2*s)⁻¹ • y)
            let c := packet7C3NativePComposition G j J
            let η := nativeJetLatticeRowMeasure (fun z => s • rgIntegerDisplacement z)
              (fun y : RGAnchoredPositionTuple 1 => y.val) c
            (∫⁻ x, referenceUV_torusSteinerWeight (T/2) κ x ∂η.variation) ≤
              (B * ENNReal.ofReal (4 * ((8 : ℕ).factorial : ℝ) / (κ/2)^8 *
                Real.exp (2*κ))) *
                ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  obtain ⟨B, hB, κ₀, hκ₀, hrows⟩ := nativeUVC3_f54ScaledRow_bound
  refine ⟨κ₀, hκ₀, B^2, ENNReal.pow_ne_top hB, ?_⟩
  intro G j T κ _ _ hκ hcap
  obtain ⟨u, hu, hpin, hq, hℓ, _⟩ :=
    exists_measurableOrdinarySteinerTuple_lift T (0 : Fin 2) 1 zero_lt_one
  refine ⟨u, hu, hpin, hq, ?_⟩
  intro μ _ hμ a b s coord m J c η
  have hmeas := (measurable_pi_apply (1 : Fin 2)).comp hu
  have hm (i : Fin 2) : Measurable (fun x => coord (u x 1) i) := by
    fin_cases i
    · exact hmeas.fst
    · exact hmeas.snd
  have hn (x : Fin 2 → ℝ × ℝ) (i : Fin 2) : ‖coord (u x 1) i‖ ≤ ‖u x 1‖ := by
    fin_cases i
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hMoment (x) : ‖m x‖ ≤ ‖u x 1‖^2 := by
    rw [show m x = coord (u x 1) a * coord (u x 1) b from rfl, norm_mul, pow_two]
    exact mul_le_mul (hn x a) (hn x b) (norm_nonneg _) (norm_nonneg _)
  exact (nativeJetLatticeRowMeasure_weight_le _ _ c _
    (referenceUV_torusSteinerWeight_measurable (T/2) κ)).trans
    (nativeJetLatticeTaylorBranch_moment_le_of_coherent G j 1 T κ hκ
      B (hrows G j κ hκ.le hcap) μ hμ u hu hpin (fun x => (hℓ x).le)
      1 1 2 m ((hm a).mul (hm b)) hMoment)

/-- Reconstruction is linear on signed pinned coefficients. Both
integrals are taken before the lattice coefficient is differenced. -/
theorem packet7C3NativePComposition_sub
    (G : AdaptedInfraredCutoffData) (j n : ℕ)
    (μ ν : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ u ∂μ.variation, u 0 = 0) (hν : ∀ᵐ u ∂ν.variation, u 0 = 0)
    (y : RGAnchoredPositionTuple n) :
    packet7C3NativePComposition G j (μ-ν) y =
      packet7C3NativePComposition G j μ y - packet7C3NativePComposition G j ν y := by
  let k := packet7C3NativeP G j
  let X := Fin (n+1) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (w : ℝ × ℝ) (u : X) := ∏ i, k (w + u i - rgIntegerDisplacement (y.val i))
  have hk : Continuous k := (jetF54SamplingKernel G).continuous G.shell j
  obtain ⟨C, hC, H⟩ := o4Ward_f54Sampling_row_bound
  have hsite : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
    ext <;> simp [rgIntegerDisplacement]
  have hbound (z : ℝ × ℝ) : ‖k z‖ₑ ≤ C := by
    have h := ENNReal.le_tsum (f := fun a : ℤ × ℤ => ‖k (z-rgIntegerDisplacement a)‖ₑ) 0
    rw [hsite, sub_zero] at h
    exact h.trans ((H G j).1 z)
  have hF : Measurable (Function.uncurry F) := by
    apply Finset.measurable_prod _
    intro i _
    have hi : Measurable (fun p : (ℝ × ℝ) × X =>
        p.1 + p.2 i - rgIntegerDisplacement (y.val i)) := by fun_prop
    exact hk.measurable.comp hi
  have hprod {m : ℕ} (v : Fin m → ℂ) : ‖∏ i, v i‖ₑ = ∏ i, ‖v i‖ₑ := by
    simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  have hlegs (ξ : VectorMeasure X ℂ) [IsFiniteMeasure ξ.variation] (w : ℝ × ℝ) :
      ξ.Integrable (F w) := by
    refine ⟨(hF.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hb (u : X) : ‖F w u‖ₑ ≤ C^(n+1) := by
      simp only [F, hprod]
      exact (Finset.prod_le_prod fun _ _ => hbound _).trans_eq (by simp)
    exact (lintegral_mono hb).trans_lt (by rw [lintegral_const]; finiteness)
  let A (ξ : VectorMeasure X ℂ) (w : ℝ × ℝ) := ∫ᵛ u, F w u ∂[B; ξ]
  have hout (ξ : VectorMeasure X ℂ) [IsFiniteMeasure ξ.variation]
      (hξ : ∀ᵐ u ∂ξ.variation, u 0 = 0) : Integrable (A ξ) := by
    have hb (w : ℝ × ℝ) (u : X) (hu : u 0 = 0) : ‖F w u‖ₑ ≤ ‖k w‖ₑ * C^n := by
      have hzero : rgIntegerDisplacement (0, 0) = 0 := hsite
      simp only [F, Fin.prod_univ_succ, hu, y.property, hzero, add_zero, sub_zero, enorm_mul,
        hprod]
      apply mul_le_mul' le_rfl
      exact (Finset.prod_le_prod fun _ _ => hbound _).trans_eq (by simp)
    refine ⟨hF.stronglyMeasurable.integral_vectorMeasure_prod_right'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hA (w : ℝ × ℝ) : ‖A ξ w‖ₑ ≤ ‖k w‖ₑ * (C^n * ξ.variation Set.univ) := by
      have hB : ‖B‖ₑ = 1 := ContinuousLinearMap.opENorm_mul ℝ ℂ
      calc
        _ ≤ ∫⁻ u, ‖F w u‖ₑ ∂ξ.variation := by
          simpa only [A, hB, one_mul] using
            (VectorMeasure.enorm_integral_le_lintegral_enorm (μ := ξ) (B := B) (f := F w))
        _ ≤ _ := (lintegral_mono_ae (hξ.mono fun u hu => hb w u hu)).trans_eq
          (by rw [lintegral_const, mul_assoc])
    refine (lintegral_mono hA).trans_lt ?_
    rw [lintegral_mul_const _ hk.measurable.enorm]
    exact ENNReal.mul_lt_top (((H G j).2).trans_lt hC.lt_top) (by finiteness)
  change (∫ w, A (μ-ν) w) = (∫ w, A μ w) - (∫ w, A ν w)
  rw [← integral_sub (hout μ hμ) (hout ν hν)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    VectorMeasure.integral_sub_vectorMeasure (hlegs μ w) (hlegs ν w))

/-- In the outgoing lattice weight the representation of the signed
finite-minus-limiting contact costs only the difference of the amplitudes.
The period enters solely through the definition of the comparison weight. -/
theorem nativeJetLatticeRowMeasure_contact_error_le
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (T κ : ℝ) [Fact (0 < T)]
    (hκ : 0 ≤ κ) (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (infraredScale G.shell j • x) (infraredScale G.shell j • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (a b : ℂ) :
    let s := infraredScale G.shell j
    let μ := VectorMeasure.dirac (0 : Fin (n+1) → ℝ × ℝ) (a-b)
    let η := nativeJetLatticeRowMeasure (fun z => s • rgIntegerDisplacement z)
      (fun y : RGAnchoredPositionTuple n => y.val) (packet7C3NativePComposition G j μ)
    (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂η.variation) ≤ B^(n+1) * ‖a-b‖ₑ := by
  intro s μ η
  have : IsFiniteMeasure μ.variation := by
    constructor
    simp [μ, VectorMeasure.variation_dirac]
  have hpin : ∀ᵐ u ∂μ.variation, u 0 = 0 := by
    dsimp [μ]
    rw [VectorMeasure.variation_dirac]
    exact Measure.ae_smul_measure (by simp [ae_dirac_eq]) _
  have h := packet7C3NativePComposition_torusWeight_le G j n s T κ hκ B hrow μ hpin
  have hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ (s • x) ∂μ.variation) = ‖a-b‖ₑ := by
    change (∫⁻ x, referenceUV_torusSteinerWeight T κ (s • x) ∂
      (VectorMeasure.dirac (0 : Fin (n+1) → ℝ × ℝ) (a-b)).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac']
    · simp only [smul_zero, referenceUV_torusSteinerWeight_zero, smul_eq_mul, mul_one]
    · exact (referenceUV_torusSteinerWeight_measurable T κ).comp
        (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul _)
  refine (nativeJetLatticeRowMeasure_weight_le _ _ _ _
    (referenceUV_torusSteinerWeight_measurable T κ)).trans (h.trans_eq ?_)
  change B^(n+1) * (∫⁻ x, referenceUV_torusSteinerWeight T κ (s • x) ∂μ.variation) = _
  rw [hμ]

end TiltedIsing.Impl.Reference.Packet7R1
