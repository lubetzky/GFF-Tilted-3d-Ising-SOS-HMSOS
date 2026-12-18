-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHistoryBound
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceVanishing
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral

/-! # The rooted Haar tree estimate with C.3 shell lines -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The profile-independent part of the rooted Haar estimate. The
absolute covariance enters only through the weighted edge on the
quotient and its value on a displacement of lifts. -/
theorem nativeUV_torusShellTree_integral_le_of_edgeMass
    {n : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (K : Bool → (ℝ × ℝ) → ℂ) (edge : Bool → ReferenceUVSquareTorus L → ℝ≥0∞)
    (hEdge : ∀ ω, Measurable (edge ω))
    (hPair : ∀ ω a b,
      edge ω (referenceUV_toSquareTorus L (a-b)) =
        ENNReal.ofReal (‖K ω (a-b)‖ *
          referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L a)
            (referenceUV_toSquareTorus L b)))
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, I (p i))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, I i.val)
    (ω : {i : Fin (n+1) // i ≠ root} → Bool) (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        (∏ i : {i : Fin (n+1) // i ≠ root},
          ‖K (ω i)
            (R c i.val (b i) - R c (p i) (a i))‖ₑ)
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ i : {i : Fin (n+1) // i ≠ root},
            ∫⁻ z, edge (ω i) z ∂volume) := by
  classical
  intro G R
  let V := {i : Fin (n+1) // i ≠ root}
  let X := ∀ i, I i → ℝ × ℝ
  let W := fun (x : X) => ∏ i, referenceUV_torusSteinerWeight L κ (x i)
  let F := fun i : V => edge (ω i)
  let d := fun (i : V) (x : X) =>
    referenceUV_toSquareTorus L (x i.val (b i)) - referenceUV_toSquareTorus L (x (p i) (a i))
  have hW : Measurable W := Finset.measurable_prod _ fun i _ =>
    (referenceUV_torusSteinerWeight_measurable L κ).comp (measurable_pi_apply i)
  have hd (i : V) : Measurable (d i) := by
    exact ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (b i)).comp (measurable_pi_apply i.val))).sub
      ((referenceUV_toSquareTorus_measurable L).comp
        ((measurable_pi_apply (a i)).comp (measurable_pi_apply (p i))))
  have hF (i : V) : Measurable (F i) := hEdge (ω i)
  have : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have hin := referenceUV_rootedTree_haarMass_with_weight
    (volume : Measure G) (Measure.pi μ) root rank hr p hp d hd F hF W hW
  rw [show (∫⁻ x, W x ∂Measure.pi μ) =
    ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i from
    lintegral_pi_mul μ _ (fun i => referenceUV_torusSteinerWeight_measurable (I := I i) L κ)] at hin
  rw [← hin]
  apply lintegral_mono
  intro c
  let Y := fun i => Finset.univ.image (fun j : I i => referenceUV_toSquareTorus L (R c i j))
  let Q := fun i : V => referenceUV_toSquareTorus L (R c i.val (b i))
  let P := fun i : V => referenceUV_toSquareTorus L (R c (p i) (a i))
  have hset : Finset.univ.image (fun j : J => referenceUV_toSquareTorus L (R c (keep j).1 (keep j).2)) ⊆
      Finset.univ.biUnion Y := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨(keep j).1, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ (keep j).2)⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty (I root))
  have hn : (Finset.univ.biUnion Y).Nonempty := ⟨referenceUV_toSquareTorus L (R c root i),
    Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have hg := (referenceUV_steinerWeight_mono κ hκ hn hset).trans
    (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp Y P Q
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (a i)))
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (b i))))
  have hnonneg (B : Finset G) : 0 ≤ referenceUV_steinerWeight κ B := by
    unfold referenceUV_steinerWeight
    positivity
  have hE (i : V) : 0 ≤ referenceUV_steinerEdgeWeight κ (P i) (Q i) := by
    unfold referenceUV_steinerEdgeWeight
    positivity
  have hh := ENNReal.ofReal_le_ofReal hg
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hnonneg (Y i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg (Y i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hE i)] at hh
  have hw (i : Fin (n+1)) :
      ENNReal.ofReal (referenceUV_steinerWeight κ (Y i)) =
        referenceUV_torusSteinerWeight L κ (c.2 i) :=
    referenceUV_torusSteinerWeight_restore L κ (c.1 i,c.2 i)
  simp_rw [hw] at hh
  refine le_trans (b := ((∏ i, referenceUV_torusSteinerWeight L κ (c.2 i)) *
    (∏ i : V, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (P i) (Q i)))) *
    (∏ i : V, ‖K (ω i)
      (R c i.val (b i) - R c (p i) (a i))‖ₑ)) ?_ ?_
  · exact mul_le_mul' hh le_rfl
  apply le_of_eq
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hq (v : Fin (n+1)) (u : I v) :
      referenceUV_toSquareTorus L (R c v u) = referenceUV_toSquareTorus L (c.2 v u) + c.1 v :=
    referenceUV_squareCellLift_quotient L _
  have he : referenceUV_toSquareTorus L (R c i.val (b i) - R c (p i) (a i)) =
      c.1 i.val + (d i c.2 - c.1 (p i)) := by
    change (_ : AddCircle L × AddCircle L) = _
    have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus L (u-v) =
        referenceUV_toSquareTorus L u - referenceUV_toSquareTorus L v :=
      Prod.ext (AddCircle.coe_sub L u.1 v.1) (AddCircle.coe_sub L u.2 v.2)
    rw [hsub, hq, hq]
    unfold d
    abel
  unfold F
  rw [← he, hPair, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm, mul_comm]
  unfold referenceUV_steinerEdgeWeight
  rw [dist_comm]

/-- The actual integer C.3 shell pays one C.3 weighted Haar line per
edge in a rooted tree of restored blocks. -/
theorem nativeUVC3ShellTree_integral_le
    {n : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (κ : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, I (p i))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, I i.val)
    (ω : {i : Fin (n+1) // i ≠ root} → Bool) (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        (∏ i : {i : Fin (n+1) // i ≠ root},
          ‖nativeUVC3FiniteShellKernel L hL M h (ω i)
            (R c i.val (b i) - R c (p i) (a i))‖ₑ)
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ i : {i : Fin (n+1) // i ≠ root},
            ∫⁻ z, nativeUVC3TorusShellEdgeMass L hL M h (ω i) κ z ∂volume) := by
  apply nativeUV_torusShellTree_integral_le_of_edgeMass L κ hκ (nativeUVC3FiniteShellKernel L hL M h)
    (fun chirality => nativeUVC3TorusShellEdgeMass L hL M h chirality κ) _ _ root rank hr p hp a b ω keep μ
  · intro chirality
    let F := fun x : ℝ × ℝ => ‖nativeUVC3FiniteShellKernel L hL M h chirality x‖ *
      ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))
    have hF : Continuous F := by unfold F nativeUVC3FiniteShellKernel referenceDensityTorusRawFourierPhase; fun_prop
    exact hF.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)
  · intro chirality
    exact nativeUVC3TorusShellEdgeMass_eq L hL M h chirality κ

private theorem nativeUVC3FiniteShell_norm_neg
    (L : ℝ) (hL : 0 < L) (M : ℕ) (k : ℤ) (hkM : k ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    ‖nativeUVC3FiniteShellKernel L hL M k ω (-x)‖ = ‖nativeUVC3FiniteShellKernel L hL M k ω x‖ := by
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hprev : k - 1 ≤ M := (sub_le_self _ (by norm_num)).trans hkM
  have hodd (q : ℤ) (hq : q ≤ M) :
      nativeUVC3SpatialBand L hL q M ω (-x) = -nativeUVC3SpatialBand L hL q M ω x := by
    rw [← nativeUVC3TopSpatialBand_one L hL q M hq ω (-x),
      ← nativeUVC3TopSpatialBand_one L hL q M hq ω x]
    exact topSpatialBand_neg L hL t q M ω x
  have hsub (y : ℝ × ℝ) : nativeUVC3FiniteShellKernel L hL M k ω y =
      nativeUVC3SpatialBand L hL (k-1) M ω y - nativeUVC3SpatialBand L hL k M ω y := by
    rw [nativeUVC3SpatialBand_step L hL k M ω y, add_sub_cancel_left]
  rw [hsub (-x), hsub x, hodd _ hprev, hodd _ hkM, neg_sub_neg, norm_sub_rev]

/-- The BBF history joins specified slots of its parent and child blocks.
After Haar restoration and the test, its spatial cost is one shell
mass per tree edge and one pinned variation per incoming block. -/
theorem nativeUVC3ShellHistory_integral_le
    {n m : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (hM : h ≤ M)
    (κ : ℝ) (hκ : 0 ≤ κ) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1))
    (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    let C := fun c => nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        ‖contractionCovarianceProduct (C c) H.val‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ k : Fin S.toList.length, ∫⁻ z, nativeUVC3TorusShellEdgeMass L hL M h
            (χ (jetKernelOneStepHistoryBlackEmbedding H.val k)) κ z ∂volume) := by
  classical
  intro G R C
  let V := {v : Fin (n+1) // v ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let hT : T.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let e := jetKernelOneStepParentLineIndex S hS root
  let A (i : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e i)
  let D (i : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e i)
  have hr (i : Fin (n+1)) (hi : i ≠ root) : T.dist root root < T.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hk (i : V) : ∃ (a : I (p i)) (b : I i.val), ∀ c,
      ‖(C c) (A i) (D i)‖ₑ ≤
        ‖nativeUVC3FiniteShellKernel L hL M h (χ (A i))
          (R c i.val b - R c (p i) a)‖ₑ := by
    have hv : s((B (A i)).1, (W (D i)).1) = s(i.val, p i) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
    have hc (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) :
        ‖(C c) (A i) (D i)‖ₑ ≤
          ‖nativeUVC3FiniteShellKernel L hL M h (χ (A i))
            (R c (B (A i)).1 (B (A i)).2 - R c (W (D i)).1 (W (D i)).2)‖ₑ := by
      unfold C nativeUVC3ShellOccurrenceCovariance
      simp only [Matrix.of_apply]
      split
      · simp only [enorm_neg, le_refl]
      · simp
    rcases Sym2.eq_iff.mp hv with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · refine ⟨hw ▸ (W (D i)).2, hb ▸ (B (A i)).2, fun c => (hc c).trans_eq ?_⟩
      generalize heB : B (A i) = B0 at hb ⊢
      generalize heW : W (D i) = W0 at hw ⊢
      rcases B0 with ⟨v,b⟩
      rcases W0 with ⟨u,a⟩
      dsimp only at hb hw
      subst v
      subst u
      rfl
    · refine ⟨hb ▸ (B (A i)).2, hw ▸ (W (D i)).2, fun c => (hc c).trans_eq ?_⟩
      generalize heB : B (A i) = B0 at hb ⊢
      generalize heW : W (D i) = W0 at hw ⊢
      rcases B0 with ⟨u,a⟩
      rcases W0 with ⟨v,b⟩
      dsimp only at hb hw
      subst v
      subst u
      simp only [← ofReal_norm]
      congr 1
      rw [← neg_sub, nativeUVC3FiniteShell_norm_neg L hL M h hM]
  choose a b hab using hk
  have ht := nativeUVC3ShellTree_integral_le L hL M h κ hκ root (fun i => T.dist i root)
    hr p (renormalizedAnchorParent_decreases T hT root) a b (fun i => χ (A i)) keep μ
  rw [Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ∫⁻ z, nativeUVC3TorusShellEdgeMass L hL M h (χ (jetKernelOneStepHistoryBlackEmbedding H.val k)) κ z ∂volume)] at ht
  refine le_trans ?_ ht
  apply lintegral_mono
  intro c
  refine mul_le_mul' le_rfl ?_
  rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ENNReal.ofReal ‖C c (jetKernelOneStepHistoryBlackEmbedding H.val k)
      (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
  exact Finset.prod_le_prod' fun i _ => by simpa only [A, D, ofReal_norm] using hab i c

end TiltedIsing.Impl.Reference
