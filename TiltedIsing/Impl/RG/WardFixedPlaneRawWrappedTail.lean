-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.WardFixedPlaneRawOrderSplit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.RG.WardFixedPlaneRawPlaneReserve
import TiltedIsing.Impl.Reference.NativeUVInputC3TopResidualWinding
import TiltedIsing.Impl.Reference.NativeUVInputC3TopInteriorShellBounds
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellWinding
import TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedEndpointAssembly
import TiltedIsing.Impl.RG.ReferencePlanarFiniteSizeMemory
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootMovingLimit
import all TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
open TiltedIsing.Impl.Reference

abbrev Rows := (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
  VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ

noncomputable def diff (X Y : Rows) : Rows := fun f hf β r => X f hf β r - Y f hf β r

noncomputable def tor (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (t : NativeUVC3TopDilation) (h n : ℕ) : Rows := fun _ _ β r =>
  nativeUVC3TopCoefficient T a ht ha t h n (r+2) Fin.elim0 β (.inl ⟨0, by omega⟩)

noncomputable def pl (a : ℝ) (t : NativeUVC3TopDilation) (h n : ℕ) :
    Rows := fun _ _ β r =>
  nativeUVC3TopPlaneCoefficient (r := r+2) t a h n Fin.elim0 β (.inl ⟨0, by omega⟩)

noncomputable def wrap (T : ℝ) [Fact (0 < T)] (X : Rows) : Rows := fun f hf β r =>
  referenceUV_wrappedCoefficientReanchor T (.inl ⟨0, by omega⟩) (X f hf β r)

noncomputable def mass (T κ F R : ℝ) [Fact (0 < T)] (X : Rows) : ℝ≥0∞ :=
  ∑' f, ∑' r, ENNReal.ofReal (F^f) * ENNReal.ofReal (R^(r+2)) *
    (if hf : 2 ≤ f then ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(X f hf β r).variation else 0)

noncomputable def D (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (κ ε R : ℝ) (t : NativeUVC3TopDilation) (n h : ℕ) :=
  referenceUV_uvNormScale h * mass T κ (referenceUV_fermionFugacity ε h) R
    (diff (tor T a ht ha t h n) (wrap T (pl a t h n)))

def unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩

private theorem mass_sub (T κ F R : ℝ) [Fact (0 < T)] (X Y : Rows) :
    mass T κ F R (diff X Y) ≤ mass T κ F R X + mass T κ F R Y := by
  unfold mass
  simp only [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  apply mul_le_mul' le_rfl
  split_ifs with hf
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    have hv : (diff X Y f hf β r).variation ≤
        (X f hf β r).variation + (Y f hf β r).variation := VectorMeasure.variation_sub_le
    exact (lintegral_mono' hv le_rfl).trans_eq (lintegral_add_measure _ _ _)
  · simp

private theorem tor_le (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (t u : NativeUVC3TopDilation) (n m : ℕ)
    (κ δ F R : ℝ) (hk : κ ≤ δ) (hr : 0 ≤ R) (z : ℝ≥0∞) :
    mass T κ F R (diff (tor T a ht ha t 0 n) (tor T a ht ha u 0 m)) ≤
      referenceUV_uvJointMass (ENNReal.ofReal R) z
        (nativeUVC3TopSteinerInputDifferenceMass T a ht ha u t m n 0 δ F) := by
  classical
  unfold mass referenceUV_uvJointMass
  rw [ENNReal.tsum_comm]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) _)
  refine ENNReal.tsum_le_tsum fun r => le_trans ?_ (ENNReal.le_tsum 0)
  refine ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f
  swap
  · simp [hf]
  by_cases he : Even f
  · let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
    simp only [nativeUVC3TopSteinerInputDifferenceMass, dite_eq_left hf,
      dite_eq_left (And.intro hf he), Fintype.sum_unique, referencePlanar_firstSlot_eq f hf,
      pow_zero, mul_one, ENNReal.ofReal_pow hr, diff, tor]
    rw [mul_comm (ENNReal.ofReal (F^f)), mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ =>
      lintegral_mono (referenceTorus_torusSteinerWeight_mono T hk)))
  · simp [hf, diff, tor, nativeUVC3TopCoefficient_eq_zero_of_odd
      (Nat.not_even_iff_odd.mp he)]

private noncomputable def sideTor (a : ℝ) (ha : 0 < a)
    (t : NativeUVC3TopDilation) (h n k : ℕ) : Rows :=
  let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  tor (referencePlanar_side k) a (referencePlanar_side_pos k) ha t h n

private theorem vol (a : ℝ) (ha : 0 < a) (t : NativeUVC3TopDilation)
    (h n : ℕ) (hn : h ≤ n) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
    Tendsto (fun k => VectorMeasure.etvDist (pl a t h n f hf β r)
      (sideTor a ha t h n k f hf β r)) atTop (𝓝 0) := by
  let : Nonempty (Fin (r+2+0)) := ⟨⟨0, by omega⟩⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro d hd
  obtain ⟨L,H⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r+2)
    ha le_rfl t h n hn Fin.elim0 β (Sum.inl ⟨0, by omega⟩) d hd
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop L] with k hk
  let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  exact (H _ (referencePlanar_side_pos k) hk a ⟨le_rfl, le_rfl⟩).le

private theorem wrap_le (T a : ℝ) [Fact (0 < T)] (ha : 0 < a)
    (t u : NativeUVC3TopDilation) (n m : ℕ) (κ F R : ℝ) (hk : 0 ≤ κ) (B : ℝ≥0∞)
    (H : ∀ (S : ℝ) [Fact (0 < S)] (hs : 0 < S), 1 ≤ S →
      mass S κ F R (diff (tor S a hs ha t 0 n) (tor S a hs ha u 0 m)) ≤ B) :
    mass T κ F R (diff (wrap T (pl a t 0 n)) (wrap T (pl a u 0 m))) ≤ B := by
  classical
  let X := diff (wrap T (pl a t 0 n)) (wrap T (pl a u 0 m))
  let Y k := diff (sideTor a ha t 0 n k) (sideTor a ha u 0 m k)
  let P (f r : ℕ) := if hf : 2 ≤ f then ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x
      ∂(X f hf β r).variation else 0
  let Q (k f r : ℕ) := if hf : 2 ≤ f then ∑ β, ∫⁻ x, referencePlanar_torusSteinerWeight k κ x
      ∂(Y k f hf β r).variation else 0
  have hp (f r : ℕ) : P f r ≤ liminf (fun k => Q k f r) atTop := by
    by_cases hf : 2 ≤ f
    swap
    · simp [P, hf]
    let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
    simp only [P, Q, dite_eq_left hf]
    refine (Finset.sum_le_sum fun β _ => ?_).trans (referencePlanar_fintypeSum_liminf_le _)
    let V := pl a t 0 n f hf β r - pl a u 0 m f hf β r
    have hv : Tendsto (fun k => (V-Y k f hf β r).variation univ) atTop (𝓝 0) := by
      have h₁ := vol a ha t 0 n (Nat.zero_le _) f hf β r
      have h₂ := vol a ha u 0 m (Nat.zero_le _) f hf β r
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le) (fun k => ?_)
      simp only [V, Y, diff, VectorMeasure.etvDist]
      rw [sub_sub_sub_comm]
      exact VectorMeasure.variation_sub_le univ
    have hx : X f hf β r = referenceUV_wrappedCoefficientReanchor T j V :=
      (map_sub (referenceUV_wrappedCoefficientReanchor T j) _ _).symm
    rw [hx]
    refine (referenceUV_wrappedCoefficientReanchor_weighted_le T κ j V).trans ?_
    refine (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar T κ hk)).trans ?_
    exact referencePlanar_lintegral_variation_le_liminf _ V hv _
      (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
      (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hk)
  let z (f r : ℕ) := ENNReal.ofReal (F^f) * ENNReal.ofReal (R^(r+2))
  calc
    _ ≤ ∑' f, ∑' r, liminf (fun k => z f r * Q k f r) atTop := by
      refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
      rw [ENNReal.liminf_const_mul_of_ne_top (by unfold z; finiteness : z f r ≠ ⊤)]
      exact mul_le_mul' le_rfl (hp f r)
    _ ≤ ∑' f, liminf (fun k => ∑' r, z f r * Q k f r) atTop :=
      ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
    _ ≤ liminf (fun k => ∑' f, ∑' r, z f r * Q k f r) atTop :=
      referencePlanar_tsum_liminf_le _
    _ ≤ B := by
      refine liminf_le_of_frequently_le' (Eventually.of_forall ?_).frequently
      intro k
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact H _ (referencePlanar_side_pos k) (by change 1 ≤ (k : ℝ)+1; simp)

private theorem empty (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (hs : 1 ≤ T) (κ ε R : ℝ) (n : ℕ) : D T a ht ha κ ε R unitTop n n = 0 := by
  obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds a 0 ha le_rfl
  let Z : Rows := fun _ _ _ _ => 0
  have hz (S : ℝ) [Fact (0 < S)] (hS : 0 < S) (h : 1 ≤ S) :
      tor S a hS ha unitTop n n = Z := by
    funext f hf β r
    exact nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
      (r := r+2) (by omega) S a hS ha (H S hS h).continuous n Fin.elim0 β (.inl ⟨0, by omega⟩)
  have hp : pl a unitTop n n = Z := by
    funext f hf β r
    have h := vol a ha unitTop n n le_rfl f hf β r
    have hy (k : ℕ) : sideTor a ha unitTop n n k = Z := by
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact hz _ (referencePlanar_side_pos k) (by change 1 ≤ (k : ℝ)+1; simp)
    simp only [hy] at h
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds h)
  rw [D, hz T ht hs, hp]
  simp [mass, diff, wrap, Z]

private theorem prefix_le (D₀ : ℕ → ℝ≥0∞) (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hz : D₀ n = 0)
    (hs : ∀ h < n, D₀ h ≤ 9 * D₀ (h+1) + ENNReal.ofReal x) :
    D₀ 0 ≤ ENNReal.ofReal (10^n * x) := by
  have H (k : ℕ) : ∀ h, h+k=n → D₀ h ≤ ENNReal.ofReal (10^k * x) := by
    induction k with
    | zero =>
      intro h he
      rw [show h = n by omega, hz]
      exact zero_le
    | succ k ih =>
      intro h he
      refine (hs h (by omega)).trans ((add_le_add (mul_le_mul' le_rfl
        (ih (h+1) (by omega))) le_rfl).trans ?_)
      rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hx]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      have hone : (1 : ℝ) ≤ 10^k := one_le_pow₀ (by norm_num)
      linarith only [le_mul_of_one_le_left hx hone]
  exact H n 0 (zero_add n)

private theorem balance (c : ℝ) (hc : 0 < c) :
    ∃ b > 0, ∃ d > 0, ∀ (L A C : ℝ), 0 ≤ L → 0 ≤ A → 0 ≤ C →
    ∀ X : ℕ → ℝ≥0∞,
    (∀ n m : ℕ, m ≤ n → X n ≤ ENNReal.ofReal
      (A*(3/4 : ℝ)^m + 10^m*(C*Real.exp (-c*√L)))) →
    ∀ᶠ n in atTop, X n ≤ ENNReal.ofReal ((1+b*(A+C))*Real.exp (-d*√L)) := by
  obtain ⟨b,d,hb,hd,H⟩ := referencePlanar_p115_finiteSizeLimit_of_cutoffBounds
    10 (3/4) c (by norm_num) (by norm_num) (by norm_num) hc
  refine ⟨b,hb,d,hd,?_⟩
  intro L A C hL hA hC X hX
  have ht : Tendsto (fun n : ℕ => A*(3/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul A
  filter_upwards [ht.eventually (Iio_mem_nhds (Real.exp_pos (-d*√L)))] with n hn
  change A*(3/4 : ℝ)^n < Real.exp (-d*√L) at hn
  have hf : X n ≠ ⊤ := ne_of_lt ((hX n n le_rfl).trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_toReal hf]
  apply ENNReal.ofReal_le_ofReal
  have hp (m : ℕ) (hm : m ≤ n) := (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mpr
    (hX n m hm)
  have hd' := H L A C ((X n).toReal - Real.exp (-d*√L)) hL hA hC
  suffices hh : (X n).toReal - Real.exp (-d*√L) ≤ b*(A+C)*Real.exp (-d*√L) by linarith
  apply hd'
  intro m
  rcases le_total m n with hm | hm
  · have h := hp m hm
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    linarith only [h, Real.exp_pos (-d*√L)]
  · have h := hp n le_rfl
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 10) hm) (show 0 ≤ C*Real.exp (-c*√L) by positivity)
    linarith only [hn, h, hpow, show 0 ≤ A*(3/4 : ℝ)^m by positivity]

private theorem compare (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (hs : 1 ≤ T) (κ ε R : ℝ) (hk : 0 ≤ κ)
    (t : NativeUVC3TopDilation) (n m : ℕ) (B : ℝ≥0∞)
    (H : ∀ (S : ℝ) [Fact (0 < S)] (hS : 0 < S), 1 ≤ S →
      mass S κ (referenceUV_fermionFugacity ε 0) R
        (diff (tor S a hS ha t 0 n) (tor S a hS ha unitTop 0 m)) ≤ B) :
    D T a ht ha κ ε R t n 0 ≤ B+B + D T a ht ha κ ε R unitTop m 0 := by
  let F := referenceUV_fermionFugacity ε 0
  let X := tor T a ht ha t 0 n
  let Y := wrap T (pl a t 0 n)
  let U := tor T a ht ha unitTop 0 m
  let V := wrap T (pl a unitTop 0 m)
  have he : diff X Y = diff (diff (diff X U) (diff Y V)) (diff V U) := by
    funext f hf β r
    simp only [diff]
    abel
  have hr : mass T κ F R (diff V U) = mass T κ F R (diff U V) := by
    have hx (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
        (diff V U f hf β r).variation = (diff U V f hf β r).variation := by
      rw [diff, diff, ← neg_sub, VectorMeasure.variation_neg]
    simp only [mass, hx]
  simp only [D, Nat.cast_zero, referenceUV_uvNormScale, mul_zero, zpow_zero, ENNReal.ofReal_one, one_mul]
  change mass T κ F R (diff X Y) ≤ B+B + mass T κ F R (diff U V)
  rw [he]
  refine (mass_sub T κ F R (diff (diff X U) (diff Y V)) (diff V U)).trans (add_le_add ?_ hr.le)
  exact (mass_sub T κ F R (diff X U) (diff Y V)).trans (add_le_add (H T ht hs)
    (wrap_le T a ha t unitTop n m κ F R hk B H))

private theorem scaleZero_of_step (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∀ κ R C c : ℝ, 0 ≤ κ → κ ≤ δ → 0 < R → R ≤ R₀ →
    0 ≤ C → 0 < c → ∃ J > 0, ∃ w > 0,
    ∀ (a : ℝ) (ha : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ a*L →
    let T := a*L
    let ht := mul_pos (hp ha) hL
    letI : Fact (0 < T) := ⟨ht⟩
    let E := D T a ht (hp ha) κ ε R
    (∀ m h : ℕ, h < m → E unitTop m h ≤ 9 * E unitTop m (h+1) +
      ENNReal.ofReal (C*Real.exp (-c*√L))) →
    ∀ t, ∀ᶠ n in atTop, E t n 0 ≤ ENNReal.ofReal (J*Real.exp (-w*√L)) := by
  obtain ⟨δ,hδ,z,_,R₀,hR₀,N,hN,H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hp ε he hsmall
  refine ⟨δ,hδ,R₀,hR₀,?_⟩
  intro κ R C c hk hδk hR hR' hC hc
  obtain ⟨b,hb,d,hd,hbal⟩ := balance c hc
  refine ⟨1+b*(4*N+C),by positivity,d,hd,?_⟩
  intro a ha L hL hs T ht E step t
  let : Fact (0 < T) := ⟨ht⟩
  apply hbal L (4*N) C hL.le (by positivity) hC
  intro n m hmn
  have cut (S : ℝ) [Fact (0 < S)] (hS : 0 < S) (h : 1 ≤ S) :=
    (H R hR.le hR' a ha S hS h).2 unitTop t 0 m n (Nat.zero_le _) hmn
  let B := ENNReal.ofReal ((2*N)*(3/4 : ℝ)^m)
  have hcmp : E t n 0 ≤ B+B + E unitTop m 0 := by
    apply compare T a ht (hp ha) hs κ ε R hk t n m B
    intro S inst hS h
    refine (tor_le S a hS (hp ha) t unitTop n m κ δ _ R hδk hR.le
      (referenceUV_sourceFugacity z 0)).trans ?_
    simpa only [Nat.cast_zero, referenceUV_uvNormScale, mul_zero, zpow_zero,
      ENNReal.ofReal_one, one_mul, Nat.sub_zero] using cut S hS h
  have hpre := prefix_le (E unitTop m) m (C*Real.exp (-c*√L)) (by positivity)
    (empty T a ht (hp ha) hs κ ε R m) (step m)
  refine hcmp.trans ((add_le_add le_rfl hpre).trans_eq ?_)
  unfold B
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem reweight (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (κ ε R ρ s : ℝ) (he : 0 < ε) (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hs : 1 ≤ s) (hf : ρ*2 ≤ ε⁻¹*s) (t : NativeUVC3TopDilation) (n : ℕ) :
    mass T κ (ρ*2) (R/s^4) (diff (tor T a ht ha t 0 n) (wrap T (pl a t 0 n))) ≤
      D T a ht ha κ ε R t n 0 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  simp only [D, Nat.cast_zero, referenceUV_uvNormScale, mul_zero, zpow_zero, ENNReal.ofReal_one, one_mul,
    referenceUV_fermionFugacity, Real.sqrt_one, one_div]
  unfold mass
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
  by_cases hdeg : f ≤ 4*(r+2)
  · refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_mul]
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hf f)
      (le_refl (R^(r+2))) (by positivity) (by positivity)
    rw [mul_pow ε⁻¹ s f] at h
    refine h.trans ?_
    rw [mul_right_comm (ε⁻¹ ^ f) (s^f) (R^(r+2))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hdeg) (by positivity)
  · have hz (S : ℝ) [Fact (0 < S)] (hS : 0 < S) (h : 2 ≤ f) (β : Fin f → Bool × Bool) :
        tor S a hS ha t 0 n f h β r = 0 :=
      nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (r := r+2) (by omega)
        S a hS ha t 0 n Fin.elim0 β (.inl ⟨0, by omega⟩)
    have hp (h : 2 ≤ f) (β : Fin f → Bool × Bool) : pl a t 0 n f h β r = 0 := by
      have hv := vol a ha t 0 n (Nat.zero_le _) f h β r
      have hy (k : ℕ) : sideTor a ha t 0 n k f h β r = 0 := by
        let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
        exact hz _ (referencePlanar_side_pos k) h β
      simp only [hy] at hv
      exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds hv)
    by_cases h : 2 ≤ f
    · simp [h, diff, wrap, hz T ht h, hp h]
    · simp [h]

/-- The signed unit-dilation step suffices for the transported wrapped tail. -/
theorem wrappedTail_of_step (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∀ κ R C c : ℝ, 0 ≤ κ → κ ≤ δ → 0 < R → R ≤ R₀ →
    0 ≤ C → 0 < c → ∀ ρ : ℝ, 0 ≤ ρ → ∃ R' > 0, R' ≤ R ∧ ∃ J > 0, ∃ w > 0,
    ∀ (a : ℝ) (ha : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ a*L →
    let T := a*L
    let ht := mul_pos (hp ha) hL
    letI : Fact (0 < T) := ⟨ht⟩
    let E := D T a ht (hp ha) κ ε R
    (∀ m h : ℕ, h < m → E unitTop m h ≤ 9 * E unitTop m (h+1) +
      ENNReal.ofReal (C*Real.exp (-c*√L))) →
    ∀ t : NativeUVC3TopDilation,
    let X n := diff (tor T a ht (hp ha) t 0 n) (wrap T (pl a t 0 n))
    let V n f := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R'^(r+1)) *
        ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(X n f hf β r).variation
      else 0
    ∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
      ENNReal.ofReal (J*Real.exp (-w*√L)) := by
  obtain ⟨δ,hδ,R₀,hR₀,H⟩ := scaleZero_of_step K hK hp ε he hsmall
  refine ⟨δ,hδ,R₀,hR₀,?_⟩
  intro κ R C c hk hδk hR hR' hC hc ρ hρ
  obtain ⟨J,hJ,w,hw,H⟩ := H κ R C c hk hδk hR hR' hC hc
  let s := max 1 (ε*(ρ*2))
  have hs : 1 ≤ s := le_max_left _ _
  have hf : ρ*2 ≤ ε⁻¹*s := (le_inv_mul_iff₀ he).mpr (le_max_right _ _)
  let p := R/s^4
  have hsp := zero_lt_one.trans_le hs
  have hP : 0 < p := by unfold p; positivity
  have hle : p ≤ R := div_le_self hR.le (one_le_pow₀ hs)
  refine ⟨p,hP,hle,J/p,div_pos hJ hP,w,hw,?_⟩
  intro a ha L hL hsT T ht E step t X V
  let : Fact (0 < T) := ⟨ht⟩
  filter_upwards [H a ha L hL hsT step t] with n hn
  have h := (reweight T a ht (hp ha) κ ε R ρ s he hR hρ hs hf t n).trans hn
  have hid : ENNReal.ofReal p * (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) =
      mass T κ (ρ*2) p (X n) := by
    unfold mass
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    by_cases h : 2 ≤ f
    · simp only [V, dite_eq_left h, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      rw [show p^(r+2) = p^(r+1)*p from pow_succ _ _, ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    · simp [V, h]
  have heq : ENNReal.ofReal (J*Real.exp (-w*√L)) =
      ENNReal.ofReal p * ENNReal.ofReal (J/p*Real.exp (-w*√L)) := by
    rw [← ENNReal.ofReal_mul hP.le]
    congr 1
    field_simp
  rw [heq] at h
  have hu := mul_le_mul' (le_refl (ENNReal.ofReal p)⁻¹) (hid.le.trans h)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top, one_mul] using hu

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
