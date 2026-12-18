-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.WardRowFamilyStemContinuity
public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
public import TiltedIsing.Impl.Reference.NativeLagRows
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

@[expose] public section
open Filter Metric MeasureTheory
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1
namespace TiltedIsing.Impl.RG.Weak51.WardMerger
noncomputable section

variable (D : AdaptedInfraredCutoffData) (g L : ℝ)

/-- Dual response of one incoming mark. -/
def stemLinear (b : Bool) (n j : ℕ) : Field D L →ₗ[ℂ] ℂ where
  toFun := stem D g L b n j
  map_add' := stem_add D g L b n j
  map_smul' := stem_smul D g L b n j

theorem stemLinear_apply (b : Bool) (n j : ℕ) (z : Field D L) :
    stemLinear D g L b n j z = stem D g L b n j z := rfl

/-- Sum the signed exterior coordinates before taking norms. -/
theorem linear_hasSum_of_coords {p : ℕ} (E : Alg p →ₗ[ℂ] ℂ) (z : Alg p)
    (C : ℕ → Finset (Fin (4*p)) → ℂ)
    (h : ∀ u, HasSum (fun r => C r u) ((basis _).coord u z)) :
    HasSum (fun r => ∑ u, C r u * E (basis _ u)) (E z) := by
  have he : E z = ∑ u, (basis _).coord u z * E (basis _ u) := by
    conv_lhs => rw [← (basis _).sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [he]
  exact hasSum_sum fun u _ => (h u).mul_right (E (basis _ u))

/-- Scale zero of the finite, transported cutoff estimate. -/
theorem mass_at_zero (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ κ > 0, ∃ ρ > 0, ∃ γ > 0, ∃ B > (0 : ℝ),
      ∀ (s : ℝ) (hw : s ∈ K) (T : ℝ) [Fact (0 < T)] (hT : 0 < T), 1 ≤ T →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
      referenceUV_uvJointMass (ENNReal.ofReal γ) (ENNReal.ofReal ρ)
        (nativeUVC3TopSteinerInputMass T s hT (hp hw) top M 0 κ ε⁻¹) ≤ ENNReal.ofReal B := by
  obtain ⟨κ,hκ,ρ,hρ,γ,hγ,B,hB,H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hp ε hε hsmall
  refine ⟨κ,hκ,ρ,hρ,γ,hγ,B,hB,?_⟩
  intro s hw T _ hT ht top M
  simpa only [Nat.cast_zero, referenceUV_uvNormScale, referenceUV_sourceFugacity,
    referenceUV_fermionFugacity, mul_zero, zpow_zero, Real.sqrt_one, one_div,
    one_mul, mul_one, ENNReal.ofReal_one] using
    ((H γ hγ.le le_rfl s hw T hT ht).1 top M 0 (Nat.zero_le M)).2

theorem pair_hasSum_of_coords {p : ℕ} (E : Alg p →ₗ[ℂ] Alg p →ₗ[ℂ] ℂ)
    (x y : Alg p) (C F : ℕ → Finset (Fin (4*p)) → ℂ)
    (hx : ∀ u, HasSum (fun r => C r u) ((basis _).coord u x))
    (hy : ∀ u, HasSum (fun r => F r u) ((basis _).coord u y)) :
    HasSum (fun r => ∑ u, C r u * E (basis _ u) y) (E x y) ∧
    ∀ r, HasSum (fun s => ∑ v, F s v * ∑ u, C r u * E (basis _ u) (basis _ v))
      (∑ u, C r u * E (basis _ u) y) := by
  refine ⟨linear_hasSum_of_coords (E.flip y) x C hx, fun r => ?_⟩
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
    linear_hasSum_of_coords (∑ u, C r u • E (basis _ u)) y F hy

section Estimates
variable {p : ℕ} (G Z B : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞)
  (hmass : referenceUV_uvJointMass G Z W ≤ B)

include hmass in
theorem linear_enorm_le_of_degree_bounds (E : Alg p →ₗ[ℂ] ℂ) (x : Alg p)
    (C : ℕ → Finset (Fin (4*p)) → ℂ)
    (hx : ∀ u, HasSum (fun r => C r u) ((basis _).coord u x))
    (m : ℕ) (t : ℝ≥0∞)
    (h : ∀ r f, ‖∑ u : Finset (Fin (4*p)) with u.card = f,
      C r u * E (basis _ u)‖ₑ ≤ t * (G^r * Z^m * W r m f)) :
    ‖E x‖ₑ ≤ t * B := by
  refine le_trans ?_ (mul_le_mul' (le_refl t) hmass)
  unfold referenceUV_uvJointMass
  rw [← ENNReal.tsum_mul_left]
  apply (linear_hasSum_of_coords E x C hx).enorm_le_of_bounded ENNReal.summable.hasSum
  intro r
  refine le_trans ?_ (mul_le_mul' (le_refl t)
    (ENNReal.le_tsum (f := fun i => ∑' f, G^r * Z^i * W r i f) m))
  let U := (Finset.univ : Finset (Finset (Fin (4*p))))
  let F := U.image Finset.card
  have hd (u) (hu : u ∈ U) : u.card ∈ F := Finset.mem_image_of_mem _ hu
  rw [← Finset.sum_fiberwise_of_maps_to hd, ← ENNReal.tsum_mul_left]
  exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun f _ => h r f).trans
    (ENNReal.sum_le_tsum F))

include hmass in
theorem pair_enorm_le_of_degree_bounds (E : Alg p →ₗ[ℂ] Alg p →ₗ[ℂ] ℂ) (x y : Alg p)
    (C F : ℕ → Finset (Fin (4*p)) → ℂ)
    (hx : ∀ u, HasSum (fun r => C r u) ((basis _).coord u x))
    (hy : ∀ u, HasSum (fun r => F r u) ((basis _).coord u y))
    (t : ℝ≥0∞)
    (h : ∀ r f s d, ‖∑ v : Finset (Fin (4*p)) with v.card = d,
      F s v * ∑ u : Finset (Fin (4*p)) with u.card = f,
        C r u * E (basis _ u) (basis _ v)‖ₑ ≤
          (t * (G^r * Z^1 * W r 1 f)) * (G^s * Z^1 * W s 1 d)) :
    ‖E x y‖ₑ ≤ t * B * B := by
  refine linear_enorm_le_of_degree_bounds G Z B W hmass (E.flip y) x C hx 1 (t * B) ?_
  intro r f
  let R := ∑ u : Finset (Fin (4*p)) with u.card = f, C r u • E (basis _ u)
  have hi := linear_enorm_le_of_degree_bounds G Z B W hmass R y F hy 1
    (t * (G^r * Z^1 * W r 1 f)) (by
      intro s d
      simpa only [R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h r f s d)
  rw [mul_right_comm t _ B] at hi
  simpa only [R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.flip_apply] using hi

end Estimates

/-- Retained word at one activity order, with the field pin restored. -/
def pinnedWord (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) {m : ℕ} (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (r : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) : ℂ :=
  if hu : 0 < u.card then
    let s := packet7InitialRadius D / 2
    let T := s*L
    let P := packet7C3Parameters D
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))
    (((g : ℂ) / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ) *
      ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius D) L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r
            (fun i => decide (ω i = 1)) β (.inl ⟨0, hu⟩))]
  else 0

section Cutoff
variable (hL : 0 < L) (k : ℤ) (hs : 0 < packet7InitialRadius D / 2)
  (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
  [Fact (0 < (packet7InitialRadius D / 2)*L)]
  (hside : 1 ≤ (packet7InitialRadius D / 2)*L)
  (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
  (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
    nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)

include hk hside hM htop in
theorem order_eq_pinnedWord {m : ℕ} (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0)
    (r : ℕ) [Nonempty (Fin (r+m))]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (hu : u.Nonempty) :
    packet7C3WardUVOrder D g L ((M : ℤ)+k+1) r ω a u =
      pinnedWord D g L hL hs top M ω S a r u := by
  let s := packet7InitialRadius D / 2
  let T := s*L
  let hT := mul_pos hs hL
  let j : Fin u.card ⊕ Fin m := .inl ⟨0, Finset.card_pos.mpr hu⟩
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := H T hT hside
  have h := packet7C3WardUVOrder_eq_restoredPairings (r := r)
    D g L hL k hs hk top M hM htop ω S a ha u j hv.continuous hv.even
  rw [h, pinnedWord, dite_eq_left (Finset.card_pos.mpr hu)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => ?_)
  have he := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT s hs hv.continuous top 0 M (fun i => decide (ω i = 1)) β j
  simp only [Nat.cast_zero] at he
  rw [he]

variable (ω : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
  (ha : ∀ i p, p ∉ S i → a i p = 0)
  (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
    scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (x*g) L ((M : ℤ)+k+1)) ≠ 0)

include hk hside hM htop ha hVac in
theorem marks_hasSum_pinnedWord_of_vacuum
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let W := packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)
    (∀ i : Fin 2, HasSum (fun r => pinnedWord D g L hL hs top M
        (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i) r u)
      ((basis _).coord u (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1))) ∧
    HasSum (fun r => pinnedWord D g L hL hs top M ω S a r u)
      ((basis _).coord u W.normalizedMarks.2.2) := by
  intro W
  by_cases hu : u.Nonempty
  · let N : ℤ := (M : ℤ)+k+1
    have hW : scalarPart W.ordinary ≠ 0 := by
      have h := hVac 1 (by norm_num [mem_closedBall_zero_iff])
      rw [one_mul] at h
      exact h
    obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum D g L N ω a hVac
    constructor
    · intro i
      refine (wardUVWeight_single_coord_hasSum_of_summable D g L N ω a u hu i hW
        (h₁ i)).congr_fun fun r => ?_
      exact (order_eq_pinnedWord D g L hL k hs hk hside top M hM htop
        (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i) (fun _ => ha i) r u hu).symm
    · have he : (basis _).coord u W.normalizedMarks.2.2 = (basis _).coord u W.mixedLog := by
        change (basis _).coord u (W.mixedLog - algebraMap ℂ _ (scalarPart W.mixedLog)) = _
        rw [map_sub, coord_algebraMap_of_nonempty hu, sub_zero]
      rw [he]
      refine (packet7C3WardUVWeight_mixedLog_hasSum_of_summable D g L N ω a hW h₁ h₂ u).congr_fun
        fun r => ?_
      exact (order_eq_pinnedWord D g L hL k hs hk hside top M hM htop ω S a ha r u hu).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
    have hz (X : Field D L) :
        (basis _).coord ∅ (X - algebraMap ℂ _ (scalarPart X)) = 0 := by
      change scalarPart (X - algebraMap ℂ _ (scalarPart X)) = 0
      rw [map_sub, scalarPart_algebraMap, sub_self]
    constructor
    · intro i
      split <;> simp only [Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion,
        hz, pinnedWord, Finset.card_empty, lt_self_iff_false, dite_false] <;> exact hasSum_zero
    · simp only [Packet7C3MarkedWeight.normalizedMarks, hz, pinnedWord,
        Finset.card_empty, lt_self_iff_false, dite_false]
      exact hasSum_zero

include hk hside hM htop ha hVac in
theorem stem_hasSum_pinnedWord_of_vacuum (H : ℕ) :
    HasSum (fun r => ∑ u, pinnedWord D g L hL hs top M ω S a r u *
      stem D g L true H 0 (basis _ u))
      (stem D g L true H 0 (packet7C3WardUVWeight D g L ((M : ℤ)+k+1)
        (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks.2.2) := by
  exact linear_hasSum_of_coords (stemLinear D g L true H 0) _ (pinnedWord D g L hL hs top M ω S a)
    (fun u => (marks_hasSum_pinnedWord_of_vacuum D g L hL k hs hk hside top M hM htop
      ω S a ha hVac u).2)

include hk hside hM htop ha hVac in
theorem stem_bound_of_degree_bounds (H : ℕ) (G Z : ℝ≥0∞) (κ ε A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let s := packet7InitialRadius D / 2
    let W := nativeUVC3TopSteinerInputMass (s*L) s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    let C := pinnedWord D g L hL hs top M ω S a
    referenceUV_uvJointMass G Z W ≤ ENNReal.ofReal B →
    (∀ r f, ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      C r u * stem D g L true H 0 (basis _ u)‖ₑ ≤
        ENNReal.ofReal (A * q^H) * (G^r * Z^2 * W r 2 f)) →
    ‖stem D g L true H 0 (packet7C3WardUVWeight D g L ((M : ℤ)+k+1)
      (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks.2.2‖ ≤ A * B * q^H := by
  intro s W C hm h
  have hq : 0 < q := two_rpow_neg_pos _
  have e := linear_enorm_le_of_degree_bounds G Z _ W hm (stemLinear D g L true H 0)
    (packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks.2.2
    C (fun u => (marks_hasSum_pinnedWord_of_vacuum D g L hL k hs hk hside top M hM htop
      ω S a ha hVac u).2) 2 (ENNReal.ofReal (A * q^H)) h
  rw [stemLinear_apply, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    mul_right_comm A _ B] at e
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e

end Cutoff

theorem advance_eq_transfer (j : ℕ) (x : Field D L) :
    advance D g L j 0 0 x = nativeReceivingTransfer D g L j x := by
  simp only [advance, read, Bool.false_eq_true, ite_false, packet7C3WardAbsorbedWeight,
    packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_zero, mul_zero, add_zero,
    sub_zero, nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply,
    gmt20NativeLogInsertion]

/-- The full transfer acts between the input scale and the stop. -/
theorem stem_eq_evolution (b : Bool) (n k : ℕ) (x : Field D L) :
    stem D g L b n k x = scalarPart (read D g L b (k+n) 0 0
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) k (k+n) x)) := by
  let R := nativeReceivingTransfer D g L
  let z j := sourceRemainderEvolution R k j x
  have step (j) (hj : k ≤ j) : advance D g L j 0 0 (z j) = z (j+1) := by
    rw [advance_eq_transfer]
    simp only [z, sourceRemainderEvolution, ite_eq_left hj, LinearMap.comp_apply, R]
  have aux (l j : ℕ) (hj : k ≤ j) :
      stem D g L b l j (z j) = scalarPart (read D g L b (j+l) 0 0 (z (j+l))) := by
    induction l generalizing j with
    | zero => rw [stem, Nat.add_zero]
    | succ l ih =>
      rw [stem, step j hj, ih (j+1) (by omega), show j+1+l = j+(l+1) by omega]
  have hz : z k = x := by
    simp only [z, sourceRemainderEvolution_self, LinearMap.id_apply]
  exact (congrArg (stem D g L b n k) hz.symm).trans (aux n k le_rfl)

theorem singleton_step (j : ℕ) (X : Marks D L) :
    let Y := (packet7C3WardAbsorbedWeight D g L j X).normalizedMarks
    Y.1 = nativeReceivingTransfer D g L j X.1 ∧
    Y.2.1 = nativeReceivingTransfer D g L j X.2.1 := by
  intro Y
  constructor <;> simp only [Y, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
    Packet7C3MarkedWeight.normalizedMarks, nativeReceivingTransfer, nativeSourceTransfer,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]

theorem branch_eq (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ a₁ a₂
    let U := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
    U (A 0).1 = (A j).1 ∧ U (A 0).2.1 = (A j).2.1 := by
  intro A U
  let R := nativeReceivingTransfer D g L
  have evolve (x : ℕ → Field D L) (h : ∀ t, x (t+1) = R t (x t)) :
      sourceRemainderEvolution R 0 j (x 0) = x j := by
    induction j with
    | zero => simp only [sourceRemainderEvolution, LinearMap.id_apply]
    | succ i ih =>
      rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le i), LinearMap.comp_apply, ih]
      exact (h i).symm
  constructor
  · refine evolve (fun t => (A t).1) ?_
    intro t
    dsimp only [A]
    rw [packet7C3WardAbsorbedMarks]
    exact (singleton_step D g L t (A t)).1
  · refine evolve (fun t => (A t).2.1) ?_
    intro t
    dsimp only [A]
    rw [packet7C3WardAbsorbedMarks]
    exact (singleton_step D g L t (A t)).2

/-- Bilinear connected insertion in the integration variables. -/
def freshCore {p : ℕ} (C : Fin p → ℂ) (V : Alg p) :
    Alg p →ₗ[ℂ] Alg p →ₗ[ℂ] Alg p :=
  let W := expTrunc (substitute V)
  let Q := (normalizedWeightInsertion (partialWick C W)).comp ((partialWick C).comp
    ((LinearMap.mulLeft ℂ W).comp substitute.toLinearMap))
  let μ := LinearMap.mul ℂ (Alg p)
  μ.compr₂ Q - μ.compl₁₂ Q Q

theorem freshCore_apply {p : ℕ} (C : Fin p → ℂ) (V x y : Alg p) :
    freshCore C V x y = (packet7C3IntegrateMarks C V (x,y,0)).mixedLog := by
  simp only [freshCore, normalizedWeightInsertion, inverseWeight, LinearMap.sub_apply,
    LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_mul, map_zero, zero_add]

def fresh (b : Bool) (j : ℕ) : Field D L →ₗ[ℂ] Field D L →ₗ[ℂ] Field D L :=
  if b then freshCore (packet7C3RetainedCovariance D L j) (packet7C3Ordinary D g j L)
  else
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) j
    let z := P.scalarRatio (limitLocalValues c V)
    let R := rescaleEven (m := irDim c L) (1+z)⁻¹
    (freshCore (P.shellCovariance c L j z)
      (gmt20NativeShellInput P c L z (V L))).compl₁₂ R R

theorem fresh_apply (b : Bool) (j : ℕ) (x y : Field D L) :
    fresh D g L b j x y = read D g L b j x y 0 := by
  cases b <;> simp only [fresh, read, Bool.false_eq_true, ite_false, ite_true,
    LinearMap.compl₁₂_apply, freshCore_apply, packet7C3WardAbsorbedWeight, map_zero]

/-- None reads NOW. Some n reads JOIN after n further shells. -/
def merger (j : ℕ) (n : Option ℕ) : Field D L →ₗ[ℂ] Field D L →ₗ[ℂ] ℂ :=
  let U := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
  let P := (LinearMap.id : Field D L →ₗ[ℂ] Field D L) -
    (Algebra.linearMap ℂ (Field D L)).comp scalarPart
  match n with
  | none => ((fresh D g L true j).compl₁₂ U U).compr₂ scalarPart
  | some k => ((fresh D g L false j).compl₁₂ U U).compr₂
      ((stemLinear D g L true k (j+1)).comp P)

theorem merger_eq (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (j n : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ a₁ a₂
    merger D g L j none (A 0).1 (A 0).2.1 =
      scalarPart (read D g L true j (A j).1 (A j).2.1 0) ∧
    merger D g L j (some n) (A 0).1 (A 0).2.1 =
      stem D g L true n (j+1) (advance D g L j (A j).1 (A j).2.1 0) := by
  intro A
  obtain ⟨h₁,h₂⟩ := branch_eq D g L ω₁ ω₂ a₁ a₂ j
  have hx : sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).1 = (A j).1 := h₁
  have hy : sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).2.1 = (A j).2.1 := h₂
  constructor <;> simp only [merger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hx, hy,
    fresh_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Algebra.linearMap_apply, stemLinear_apply, advance]

/-- Bilinear evaluation needs only the two coordinate limits at this period. -/
theorem pair_tendsto_of_coords {p : ℕ} (E : Alg p →ₗ[ℂ] Alg p →ₗ[ℂ] ℂ)
    (X Y : ℤ → Alg p)
    (hx : ∀ u, ∃ c, Tendsto (fun N => (basis p).coord u (X N)) atTop (𝓝 c))
    (hy : ∀ u, ∃ c, Tendsto (fun N => (basis p).coord u (Y N)) atTop (𝓝 c)) :
    Tendsto (fun N => E (X N) (Y N)) atTop
      (𝓝 (E (packet7C3UVMarkLimit X) (packet7C3UVMarkLimit Y))) := by
  have hc (V : ℤ → Alg p)
      (hv : ∀ u, ∃ c, Tendsto (fun N => (basis p).coord u (V N)) atTop (𝓝 c))
      (u : Finset (Fin (4*p))) :
      Tendsto (fun N => (basis p).coord u (V N)) atTop
        (𝓝 (limUnder atTop (fun N => (basis p).coord u (V N)))) := by
    obtain ⟨_,he⟩ := hv u
    simpa only [he.limUnder_eq] using he
  have ht := tendsto_finsetSum Finset.univ fun u _ =>
    (hc X hx u).mul (tendsto_finsetSum Finset.univ fun v _ =>
      (hc Y hy v).mul_const (E (basis p u) (basis p v)))
  have expand (a b : Finset (Fin (4*p)) → ℂ) :
      E (∑ u, a u • basis p u) (∑ v, b v • basis p v) =
        ∑ u, a u * ∑ v, b v * E (basis p u) (basis p v) := by
    have outer (y : Alg p) : E (∑ u, a u • basis p u) y =
        ∑ u, a u * E (basis p u) y := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [outer]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [packet7C3UVMarkLimit, expand]
  refine ht.congr fun N => ?_
  simpa only [Module.Basis.coord_apply, Module.Basis.sum_repr] using
    (expand (fun u => (basis p).coord u (X N)) (fun v => (basis p).coord v (Y N))).symm

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
end
