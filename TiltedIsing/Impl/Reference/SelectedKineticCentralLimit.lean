-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticPin
import all TiltedIsing.Impl.Reference.SelectedCenteredHistoryLimit
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredCentralDecay
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.ReferenceUVSteinerTreeRank
import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Pinned kinetic moment on the actual ordinary history -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem rootedTree_retainedDist_le
    {n : ℕ} {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ) (hr : ∀ (i : Fin (n+1)), i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (Y : Fin (n+1) → Finset G) (hY : (Finset.univ.biUnion Y).Nonempty)
    (e₁ e₂ : {i : Fin (n+1) // i ≠ root} → G)
    (he₁ : ∀ i, e₁ i ∈ Y (p i)) (he₂ : ∀ i, e₂ i ∈ Y i.val)
    (u v : G) (hu : u ∈ Finset.univ.biUnion Y) (hv : v ∈ Finset.univ.biUnion Y) :
    dist u v ≤ (∏ i, (1 + Metric.diam (Y i : Set G))) * ∏ i, (1 + dist (e₁ i) (e₂ i)) := by
  let S : Finset G := {u,v}
  have hS : S ⊆ Finset.univ.biUnion Y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hu
    · rw [Finset.mem_singleton] at ha
      exact ha ▸ hv
  have htree := (referenceUV_steinerWeight_mono 0 le_rfl hY hS).trans
    (referenceUV_steinerWeight_tree_of_rank 0 le_rfl root rank hr p hp Y e₁ e₂ he₁ he₂)
  simp only [referenceUV_steinerWeight, referenceUV_steinerEdgeWeight, mul_zero, zero_mul,
    Real.exp_zero, mul_one] at htree
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow] at htree
  have h₁ : 0 ≤ 1 + Metric.diam (S : Set G) :=
    add_nonneg zero_le_one Metric.diam_nonneg
  have h₂ : 0 ≤ (∏ i, (1 + Metric.diam (Y i : Set G))) *
      ∏ i, (1 + dist (e₁ i) (e₂ i)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one Metric.diam_nonneg)
      (Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one dist_nonneg)
  have hh := (sq_le_sq₀ h₁ h₂).mp htree
  exact (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded (by simp [S]) (by simp [S])).trans
    ((le_add_of_nonneg_left zero_le_one).trans hh)

private theorem dist_rootedTree_contract_le
    {I : Type*} [Fintype I] {n m : ℕ} (H : ContractionHistory m n)
    (e : I ≃ Fin n) (C : Matrix (Fin m) (Fin m) ℂ) (B : ℝ)
    (G : I → ℝ)
    (h : ∀ i, ‖C (jetKernelOneStepHistoryBlackEmbedding H (e i))
      (jetKernelOneStepHistoryWhiteEmbedding H (e i))‖ ≤ B * G i) :
    ‖contractionCovarianceProduct C H‖ ≤ B^n * ∏ i, G i := by
  rw [jetKernelOneStep_history_covariance_prod, norm_prod]
  have heq : (∏ t : Fin n, ‖C (jetKernelOneStepHistoryBlackEmbedding H t)
      (jetKernelOneStepHistoryWhiteEmbedding H t)‖) =
    ∏ i : I, ‖C (jetKernelOneStepHistoryBlackEmbedding H (e i))
      (jetKernelOneStepHistoryWhiteEmbedding H (e i))‖ := (e.prod_comp _).symm
  rw [heq]
  have hcard : Fintype.card I = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [← show (∏ i : I, B * G i) = B^n * ∏ i, G i by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i

private theorem torus_shift_tuple_diam {I : Type*} [Fintype I] (T : ℝ)
    (y : I → ℝ × ℝ) (z : ℝ × ℝ) :
    Metric.diam (↑(Finset.univ.image (fun i => referenceUV_toSquareTorus T (y i+z))) :
      Set (ReferenceUVSquareTorus T)) =
    Metric.diam (↑(Finset.univ.image (fun i => referenceUV_toSquareTorus T (y i))) :
      Set (ReferenceUVSquareTorus T)) := by
  classical
  let Z : Set (ReferenceUVSquareTorus T) := ↑(Finset.univ.image fun i => referenceUV_toSquareTorus T (y i))
  have h (a : ℝ × ℝ) : referenceUV_toSquareTorus T (a+z) =
      referenceUV_toSquareTorus T a + referenceUV_toSquareTorus T z :=
    Prod.ext (AddCircle.coe_add T _ _) (AddCircle.coe_add T _ _)
  simp_rw [h]
  rw [← Function.comp_def (f := (· + referenceUV_toSquareTorus T z)),
    ← Finset.image_image, Finset.coe_image]
  exact (isometry_add_right _).diam_image Z

private theorem nativeOrdinaryKineticHistory_centralNorm_le
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (L : ℝ) (hL : 0 < L) (j : ℕ)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (hf : ∀ i, 0 < f i)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1)) (root : Fin (n+1)) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let s := packet7InitialRadius D/2
    let S := H.1.val
    let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
    let C := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (n+1) // i ≠ root}
    let p := renormalizedAnchorParent A C root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let edge (y : Y) (z : I → ℝ × ℝ) (i : I) :=
      if fwd i then z i + (off y i - P z (p i)) else P z (p i) + (off y i - z i)
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let T := s*L
    let amp : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (half_pos (packet7Radius_pos D)) hL⟩
    let bv (p : Fin m) := (pick (.inl p)).1
    let wv (q : Fin m) := (pick (.inr (.inl q))).1
    ∀ (B d C₀ : ℝ), 0 ≤ B → 0 ≤ d → 0 ≤ C₀ →
      (∀ M : Fin m → Fin m → ℂ, (∀ i j, ‖M i j‖ ≤ B) →
        ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S bv wv (Matrix.of M) t H.2.val).det‖ ≤ C₀) →
      (∀ χ ψ : Bool, ∀ u v : ℝ × ℝ,
        ‖∑ l, packet7C3RetainedPositionProbe c L T amp (χ,true) u (phiIdx l false) *
          nativeReceivingCovariance D g L j l *
          packet7C3RetainedPositionProbe c L T amp (ψ,false) v (phiIdx l true)‖ ≤
          B * Real.exp (-d * √‖referenceUV_squareCellLift T
            (referenceUV_toSquareTorus T (v-u))‖)) →
      (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
      ∀ (y : Y) (z : I → ℝ × ℝ), (∀ i, ‖edge y z i‖ ≤ T/2) →
      let Dm := ∏ i, (1 + Metric.diam (↑(Finset.univ.image
        fun a => referenceUV_toSquareTorus T (y i a)) : Set (ReferenceUVSquareTorus T)))
      ‖(T : ℂ)^2 * nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β
        (fun i l => y i l + P z i)‖ ≤ (Q.sqrtDisc * C₀ * B^S.toList.length * Dm) *
          ∏ i, ((1 + ‖edge y z i‖) * Real.exp (-d * √‖edge y z i‖)) := by
  classical
  intro Y s S A C I p k b a off fwd P edge c Q T amp bv wv B d C₀ hB hd hC₀
    hResBound Hline hn y z hz₀ Dm
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  letI : Fact (0 < T) := ⟨mul_pos hs hL⟩
  let shift (y : Y) (z : I → ℝ × ℝ) : Y := fun i l => y i l + P z i
  let R (M : Matrix (Fin m) (Fin m) ℂ) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S bv wv M t H.2.val).det
  let G (u : ℝ × ℝ) := Real.exp (-d * √‖u‖)
  let U (z : I → ℝ × ℝ) := ∏ i, G (z i)
  have hDm : 0 ≤ Dm := Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one Metric.diam_nonneg
  let pos (k : Fin m ⊕ (Fin m ⊕ Fin 2)) :=
    shift y z (pick k).1 (.inl (pick k).2)
  let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L T amp (χ p,true) (pos (.inl p)) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T amp (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
  have hLine (p q : Fin m) := Hline (χ p) (ψ q) (pos (.inl p)) (pos (.inr (.inl q)))
  have hEntry (p q : Fin m) : ‖K p q‖ ≤ B :=
    (hLine p q).trans (mul_le_of_le_one_right hB
      (Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Real.sqrt_nonneg _))))
  have hRes : ‖R K‖ ≤ C₀ := hResBound (fun p q => K p q) hEntry
  let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  have hEdge (i : I) : pos (.inl (ib (k i))) - pos (.inr (.inl (iw (k i)))) = edge y z i := by
    have hends : ((b i).1 = i.val ∧ (a i).1 = p i) ∨
        ((b i).1 = p i ∧ (a i).1 = i.val) :=
      Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root bv wv H.2 i)
    change (y (b i).1 (.inl (b i).2) + P z (b i).1) -
      (y (a i).1 (.inl (a i).2) + P z (a i).1) = _
    rcases hends with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simp only [edge, fwd, hb, hw, decide_true, ite_true, P, dite_eq_left i.property, off]
      abel
    · have hne : (b i).1 ≠ i.val := hb.trans_ne (renormalizedAnchorParent_adj A C root i).ne.symm
      have hFwd : fwd i = false := decide_eq_false_iff_not.mpr hne
      simp only [edge, hFwd, Bool.false_eq_true, ite_false, hb, hw, P,
        dite_eq_left i.property, off]
      abel
  have hProd : ‖contractionCovarianceProduct K H.2.val‖ ≤ B^S.toList.length * U (edge y z) := by
    apply dist_rootedTree_contract_le H.2.val k K B (fun i => G (edge y z i))
    intro i
    have he := hLine (ib (k i)) (iw (k i))
    rw [← neg_sub, hEdge i] at he
    have hcell : ‖-(edge y z i)‖ ≤ T/2 := by rw [norm_neg]; exact hz₀ i
    have hnorm : ‖referenceUV_squareCellLift T (referenceUV_toSquareTorus T (-(edge y z i)))‖ =
        ‖edge y z i‖ := by
      rw [referenceUV_squareCellLift_norm T (mul_pos hs hL),
        referencePlanar_norm_toSquareTorus T (mul_pos hs hL) hcell, norm_neg]
    change ‖K (ib (k i)) (iw (k i))‖ ≤ B * G (edge y z i)
    rw [hnorm] at he
    exact he
  let posT (v : Fin (n+1)) (l : Fin (f v) ⊕ Fin 0) :=
    referenceUV_toSquareTorus T (shift y z v l)
  let Yt (v : Fin (n+1)) := Finset.univ.image (posT v)
  let out (i : Fin 2) := posT (pick (.inr (.inr i))).1 (.inl (pick (.inr (.inr i))).2)
  have ht : (Finset.univ.biUnion Yt).Nonempty :=
    ⟨posT 0 (.inl ⟨0,hf 0⟩), Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hOut (i : Fin 2) : out i ∈ Finset.univ.biUnion Yt :=
    Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hEnds (i : I) : ((b i).1 = i.val ∧ (a i).1 = p i) ∨
      ((b i).1 = p i ∧ (a i).1 = i.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root bv wv H.2 i)
  let Xb (i : I) := posT (b i).1 (.inl (b i).2)
  let Xa (i : I) := posT (a i).1 (.inl (a i).2)
  let e₁ (i : I) := if fwd i then Xa i else Xb i
  let e₂ (i : I) := if fwd i then Xb i else Xa i
  have hslots (i : I) : e₁ i ∈ Yt (p i) ∧ e₂ i ∈ Yt i.val := by
    rcases hEnds i with ⟨hb,ha⟩ | ⟨hb,ha⟩
    · have hfwd : fwd i = true := decide_eq_true_eq.mpr hb
      change (if fwd i then Xa i else Xb i) ∈ Yt (p i) ∧
        (if fwd i then Xb i else Xa i) ∈ Yt i.val
      simp only [hfwd, ite_true]
      exact ⟨ha ▸ Finset.mem_image_of_mem (posT (a i).1) (Finset.mem_univ _),
        hb ▸ Finset.mem_image_of_mem (posT (b i).1) (Finset.mem_univ _)⟩
    · have hne : (b i).1 ≠ i.val := hb.trans_ne (renormalizedAnchorParent_adj A C root i).ne.symm
      have hfwd : fwd i = false := decide_eq_false_iff_not.mpr hne
      change (if fwd i then Xa i else Xb i) ∈ Yt (p i) ∧
        (if fwd i then Xb i else Xa i) ∈ Yt i.val
      simp only [hfwd, Bool.false_eq_true, ite_false]
      exact ⟨hb ▸ Finset.mem_image_of_mem (posT (b i).1) (Finset.mem_univ _),
        ha ▸ Finset.mem_image_of_mem (posT (a i).1) (Finset.mem_univ _)⟩
  have hDist (i : I) : dist (e₁ i) (e₂ i) = ‖edge y z i‖ := by
    have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus T (u-v) =
        referenceUV_toSquareTorus T u - referenceUV_toSquareTorus T v :=
      Prod.ext (AddCircle.coe_sub T _ _) (AddCircle.coe_sub T _ _)
    have he : dist (Xb i) (Xa i) = ‖edge y z i‖ := by
      rw [dist_eq_norm]
      change ‖referenceUV_toSquareTorus T (pos (.inl (ib (k i)))) -
        referenceUV_toSquareTorus T (pos (.inr (.inl (iw (k i)))))‖ = _
      rw [← hsub, hEdge]
      exact referencePlanar_norm_toSquareTorus T (mul_pos hs hL) (hz₀ i)
    dsimp only [e₁,e₂]
    split <;> first | exact he | exact (dist_comm _ _).trans he
  have hDiam (v : Fin (n+1)) :
      Metric.diam (↑(Yt v) : Set (ReferenceUVSquareTorus T)) =
        Metric.diam (↑(Finset.univ.image fun a => referenceUV_toSquareTorus T (y v a)) :
          Set (ReferenceUVSquareTorus T)) := by
    exact torus_shift_tuple_diam T (y v) (P z v)
  have hOutDist := rootedTree_retainedDist_le root (fun i => A.dist i root)
    (fun i hi => by simpa using C.pos_dist_of_ne hi) p
    (renormalizedAnchorParent_decreases A C root) Yt ht e₁ e₂
    (fun i => (hslots i).1) (fun i => (hslots i).2) (out 1) (out 0) (hOut 1) (hOut 0)
  simp only [hDiam, hDist] at hOutDist
  let O := nativeKineticTestTwo c L (ExteriorAlgebra.ιMulti ℂ 2
    (fun i => packet7C3RetainedPositionProbe c L T amp (β i) (pos (.inr (.inr i)))))
  have hO : ‖(T : ℂ)^2 * O‖ ≤ Q.sqrtDisc * (Dm * ∏ i, (1 + ‖edge y z i‖)) := by
    have he := nativeKineticTestTwo_retainedPair_area_norm_le D hL hn β (pos ∘ Sum.inr ∘ Sum.inr)
    have he' : ‖(T : ℂ)^2 * O‖ ≤ Q.sqrtDisc * dist (out 1) (out 0) := by
      simpa only [O,out,posT,pos, Function.comp_apply, Complex.ofReal_inv] using he
    exact he'.trans (mul_le_mul_of_nonneg_left hOutDist Q.sqrtDisc_pos.le)
  have hFeq : (T : ℂ)^2 * nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β
      (shift y z) = (T : ℂ)^2 * (O * (R K * contractionCovarianceProduct K H.2.val)) := rfl
  rw [hFeq, ← mul_assoc, norm_mul ((T : ℂ)^2 * O), norm_mul (R K)]
  refine (mul_le_mul hO (mul_le_mul hRes hProd (norm_nonneg _) hC₀)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg Q.sqrtDisc_pos.le (mul_nonneg hDm (Finset.prod_nonneg fun _ _ =>
      add_nonneg zero_le_one (norm_nonneg _))))).trans_eq ?_
  simp only [U, G, Finset.prod_mul_distrib]
  ac_rfl

/-- At fixed incoming positions the signed first moment of the retained
pair converges after coherent pinning of the tree. The row bound keeps
one factor of the torus diameter for each incoming block. -/
theorem nativeOrdinaryKineticHistory_centralIntegral_limit
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (hf : ∀ i, 0 < f i)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1)) (root : Fin (n+1)) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let s := packet7InitialRadius D/2
    let S := H.1.val
    let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
    let C := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (n+1) // i ≠ root}
    let p := renormalizedAnchorParent A C root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let edge (y : Y) (z : I → ℝ × ℝ) (i : I) :=
      if fwd i then z i + (off y i - P z (p i)) else P z (p i) + (off y i - z i)
    let central (L : ℝ) (y : Y) := {z : I → ℝ × ℝ | ∀ i, ‖edge y z i‖ ≤ (s*L)/2}
    let J (L : ℝ) (y : Y) := ∫ z : I → ℝ × ℝ in central L y,
      ((s*L : ℝ) : ℂ)^2 * nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β
        (fun i l => y i l + P z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    (∀ᶠ L in atTop, Measurable (J L)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L in atTop, ∀ y, ‖J L y‖ ≤ B *
        ∏ i, (1 + Metric.diam (↑(Finset.univ.image
          fun a => referenceUV_toSquareTorus (s*L) (y i a)) : Set (ReferenceUVSquareTorus (s*L))))) ∧
      ∃ Jplane : Y → ℂ, ∀ y, Tendsto (fun L => J L y) atTop (𝓝 (Jplane y)) := by
  classical
  intro Y s S A C I p k b a off fwd P edge central J
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let Z := I → ℝ × ℝ
  let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  let shift (y : Y) (z : Z) : Y := fun i l => y i l + P z i
  let F (L : ℝ) (y : Y) (z : Z) :=
    ((s*L : ℝ) : ℂ)^2 * nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β (shift y z)
  have hP (v : Fin (n+1)) : Continuous (fun z : Z => P z v) := by
    by_cases hv : v ≠ root
    · simpa only [P, dite_eq_left hv] using (continuous_apply (⟨v, hv⟩ : I))
    · simp only [P, dite_eq_right hv]
      exact continuous_const
  have hshift : Continuous (fun p : Y × Z => shift p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro l
    have h₁ : Continuous (fun y : Y => y i) := continuous_apply i
    have h₂ : Continuous (fun z : Fin (f i) ⊕ Fin 0 → ℝ × ℝ => z l) := continuous_apply l
    have hleft : Continuous (fun q : Y × Z => q.1 i l) :=
      h₂.comp (h₁.comp continuous_fst)
    change Continuous (fun q : Y × Z => q.1 i l + P q.2 i)
    exact hleft.add ((hP i).comp continuous_snd)
  have hedge (i : I) : Continuous (fun q : Y × Z => edge q.1 q.2 i) := by
    have hoff : Continuous (fun q : Y × Z => off q.1 i) := by unfold off; fun_prop
    have hz : Continuous (fun q : Y × Z => q.2 i) :=
      (show Continuous (fun z : Z => z i) from continuous_apply i).comp continuous_snd
    have hp : Continuous (fun q : Y × Z => P q.2 (p i)) := (hP (p i)).comp continuous_snd
    by_cases hi : fwd i
    · simp only [edge, ite_eq_left hi]
      exact hz.add (hoff.sub hp)
    · simp only [edge, ite_eq_right hi]
      exact hp.add (hoff.sub hz)
  let E (L : ℝ) := {q : Y × Z | ∀ i, ‖edge q.1 q.2 i‖ ≤ (s*L)/2}
  have hE (L : ℝ) : MeasurableSet (E L) := by
    rw [show E L = ⋂ i : I, {q : Y × Z | ‖edge q.1 q.2 i‖ ≤ (s*L)/2} by
      ext q
      simp [E]]
    exact MeasurableSet.iInter fun i => measurableSet_le (hedge i).norm.measurable measurable_const
  let F' (L : ℝ) := (E L).indicator (fun q : Y × Z => F L q.1 q.2)
  have hF : ∀ᶠ L in atTop, Measurable (F' L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hMode
    have hCont := (nativeOrdinaryKineticHistory_test_laws D g L hL j hMode S H.1.property
      H.2.val pick χ ψ β).1
    exact (((hCont.comp hshift).const_mul _).measurable).indicator (hE L)
  have hEq (L : ℝ) (y : Y) : J L y = ∫ z, F' L (y,z) ∂ν := by
    have hS : MeasurableSet (central L y) := (hE L).preimage (measurable_const.prodMk measurable_id)
    change (∫ z in central L y, F L y z ∂ν) = _
    rw [← integral_indicator hS]
    rfl
  refine ⟨hF.mono fun L hF => ?_, ?_⟩
  · rw [show J L = fun y => ∫ z, F' L (y,z) ∂ν from funext (hEq L)]
    exact (hF.stronglyMeasurable.integral_prod_right').measurable
  obtain ⟨B, d, hB, hd, hline⟩ := nativeCenteredRetainedProbe_contract_torus_decay D g 1 j hz 0 0
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hL : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  have hn := eventually_nativeKineticModes D
  let G (t : ℝ × ℝ) := Real.exp (-d * √‖t‖)
  have hG (t : ℝ × ℝ) : 0 ≤ G t := Real.exp_nonneg _
  have hvol : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  letI := hvol
  have hD (y : Y) : MeasurePreserving (edge y) ν ν := by
    refine referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure (ℝ × ℝ))
      root 0 (fun i => A.dist i root) ?_ p (renormalizedAnchorParent_decreases A C root) (off y) fwd
    intro i hi
    rw [SimpleGraph.dist_self]
    exact C.pos_dist_of_ne hi
  let bv (p : Fin m) := (pick (.inl p)).1
  let wv (q : Fin m) := (pick (.inr (.inl q))).1
  obtain ⟨C₀, hC₀, hResBound⟩ := occupiedResidualIntegral_bounded S H.1.property bv wv H.2.val B hB.le
  let C' := Q.sqrtDisc * C₀ * B^S.toList.length
  have hC' : 0 ≤ C' := by positivity [Q.sqrtDisc_pos]
  let Dm (L : ℝ) (y : Y) := ∏ i, (1 + Metric.diam (↑(Finset.univ.image
    fun a => referenceUV_toSquareTorus (s*L) (y i a)) : Set (ReferenceUVSquareTorus (s*L))))
  let W (z : Z) := ∏ i, ((1 + ‖z i‖) * G (z i))
  have hW : Integrable W ν := by
    change Integrable (fun z : I → ℝ × ℝ => ∏ i, (1+‖z i‖)*G (z i))
      (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
    refine Integrable.fintype_prod
      (f := fun (_ : I) (z : ℝ × ℝ) => (1+‖z‖)*G z)
      (μ := fun _ : I => (volume : Measure (ℝ × ℝ))) fun _ => ?_
    refine (referenceUV_planar_weight_integrable d hd).mono'
      (by unfold G; fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG z))]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]) (hG z)
  have hW₀ (z : Z) : 0 ≤ W z := Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (hG _)
  have hdom : ∀ᶠ L : ℝ in atTop, ∀ y z, ‖F' L (y,z)‖ ≤ (C' * Dm L y) * W (edge y z) := by
    filter_upwards [hline, hL, hn] with L Hline hL hn
    intro y z
    letI periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    have hDm : 0 ≤ Dm L y :=
      Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one Metric.diam_nonneg
    by_cases hz₀ : (y,z) ∈ E L
    · dsimp only [F']
      rw [indicator_of_mem hz₀]
      apply nativeOrdinaryKineticHistory_centralNorm_le D g L hL j pick χ ψ β hf H root
        B d C₀ hB.le hd.le hC₀ hResBound _ hn y z hz₀
      intro χ ψ u v
      simpa only [zero_mul, add_zero, mul_one] using Hline χ ψ u v
    · dsimp only [F']
      rw [indicator_of_notMem hz₀, norm_zero]
      exact mul_nonneg (mul_nonneg hC' hDm) (hW₀ _)
  have hpw (y : Y) (z : Z) : ∃ v, Tendsto (fun L => F' L (y,z)) atTop (𝓝 v) := by
    have h := tendsto_nativeOrdinaryKineticHistoryTest_area D g j
      (hz.trans_lt (by norm_num)) S H.1.property H.2.val pick χ ψ β (shift y z)
    dsimp only at h
    have hcell : ∀ᶠ L : ℝ in atTop, (y,z) ∈ E L := by
      have hside : Tendsto (fun L : ℝ => s/2*L) atTop atTop :=
        tendsto_id.const_mul_atTop (half_pos hs)
      have hbound (i : I) := hside.eventually_ge_atTop ‖edge y z i‖
      filter_upwards [Filter.eventually_all.mpr hbound] with L hl
      intro i
      exact (hl i).trans_eq (by ring)
    exact ⟨_, h.congr' (hcell.mono fun L hL => (indicator_of_mem hL _).symm)⟩
  choose lim hlim using hpw
  constructor
  · refine ⟨C' * ∫ z, W z ∂ν, mul_nonneg hC' (integral_nonneg hW₀), ?_⟩
    filter_upwards [hdom] with L hdom y
    rw [hEq]
    have hcomp := (hD y).integrable_comp_of_integrable hW
    refine (norm_integral_le_of_norm_le (hcomp.const_mul _) (Eventually.of_forall (hdom y))).trans_eq ?_
    have hi : (∫ z, W (edge y z) ∂ν) = ∫ z, W z ∂ν := by
      have hm : AEStronglyMeasurable W (ν.map (edge y)) := by
        rw [(hD y).map_eq]
        exact hW.aestronglyMeasurable
      exact ((hD y).map_eq ▸ integral_map (hD y).measurable.aemeasurable hm).symm
    rw [integral_const_mul, show (∫ z, (W ∘ edge y) z ∂ν) = _ from hi]
    change C' * Dm L y * _ = (C' * _) * Dm L y
    ring
  · refine ⟨fun y => ∫ z, lim y z ∂ν, fun y => ?_⟩
    have hSide : ∀ᶠ L : ℝ in atTop, ∀ i, 2*‖y i‖ ≤ s*L/2 := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [(tendsto_id.const_mul_atTop (half_pos hs)).eventually_ge_atTop
        (2*‖y i‖)] with L h
      exact (show 2*‖y i‖ ≤ s/2*L from h).trans_eq (by ring)
    have hDm : ∀ᶠ L : ℝ in atTop, Dm L y ≤ ∏ i, (1 + 2*‖y i‖) := by
      filter_upwards [hSide, hL] with L hSide hL
      unfold Dm
      apply Finset.prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one Metric.diam_nonneg)
      intro i _
      refine add_le_add_right ?_ (1 : ℝ)
      apply Metric.diam_le_of_forall_dist_le (by positivity : 0 ≤ 2*‖y i‖)
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus (s*L) (u-v) =
          referenceUV_toSquareTorus (s*L) u - referenceUV_toSquareTorus (s*L) v :=
        Prod.ext (AddCircle.coe_sub _ _ _) (AddCircle.coe_sub _ _ _)
      rw [dist_eq_norm, ← hsub]
      have hnorm : ‖y i a - y i b‖ ≤ 2*‖y i‖ := (norm_sub_le _ _).trans
        (by rw [two_mul]; exact add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
      rw [referencePlanar_norm_toSquareTorus _ (mul_pos hs hL) (hnorm.trans (hSide i))]
      exact hnorm
    simp_rw [hEq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (C' * ∏ i, (1+2*‖y i‖)) * W (edge y z))
      (hF.mono fun L hF =>
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      ((hdom.and hDm).mono fun L h => Eventually.of_forall fun z => (h.1 y z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hC') (hW₀ _)))
      (((hD y).integrable_comp_of_integrable hW).const_mul _) (Eventually.of_forall (hlim y))

end TiltedIsing.Impl.Reference.Packet7R1
