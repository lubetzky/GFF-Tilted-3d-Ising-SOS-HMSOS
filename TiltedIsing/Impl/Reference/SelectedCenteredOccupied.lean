-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredGram
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTreeHaarMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHistoryBound
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic

/-! # Spatial integration of the occupied centered shell histories -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem restoredTree_integral_le
    {n : ℕ} {f : Fin (n+1) → ℕ} (L : ℝ) [Fact (0 < L)]
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f (p i)))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f i.val))
    (K : {i : Fin (n+1) // i ≠ root} → (ℝ × ℝ) → ℂ)
    (hK : ∀ i, Continuous (K i))
    (hCell : ∀ i y, ‖K i (referenceUV_squareCellLift L (referenceUV_toSquareTorus L y))‖ =
      ‖K i y‖)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (D : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (B : ℝ≥0∞) (hB : ∀ x, ‖D x‖ₑ ≤ B * ∏ i : {i : Fin (n+1) // i ≠ root},
        ‖K i (x i.val (.inl (b i)) - x (p i) (.inl (a i)))‖ₑ) :
    let G := ReferenceUVSquareTorus L
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (U i))
    ‖∫ᵛ x, D x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (B * ∏ i, (U i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ i, ∫⁻ y, ‖K i (referenceUV_squareCellLift L y)‖ₑ) := by
  classical
  intro G σ
  let I := {i : Fin (n+1) // i ≠ root}
  let F (i : I) (y : G) := ‖K i (referenceUV_squareCellLift L y)‖ₑ
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let ν := Measure.pi fun i => (U i).variation
  let η := (Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod ν
  let R (x : (Fin (n+1) → G) × X) (i : Fin (n+1)) :=
    referenceUV_restoreLift L (x.1 i,x.2 i)
  let d (i : I) (x : X) : G :=
    referenceUV_toSquareTorus L (x i.val (.inl (b i))) -
      referenceUV_toSquareTorus L (x (p i) (.inl (a i)))
  have hd (i : I) : Measurable (d i) :=
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (Sum.inl (b i) : Fin (f i.val) ⊕ Fin 0)).comp
        (measurable_pi_apply i.val))).sub
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (Sum.inl (a i) : Fin (f (p i)) ⊕ Fin 0)).comp
        (measurable_pi_apply (p i))))
  have hF (i : I) : Measurable (F i) :=
    (hK i).measurable.enorm.comp (referenceUV_squareCellLift_measurable L)
  have hE : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have hEdge (x : (Fin (n+1) → G) × X) (i : I) :
      ‖K i (R x i.val (.inl (b i)) - R x (p i) (.inl (a i)))‖ₑ =
        F i (x.1 i.val + (d i x.2 - x.1 (p i))) := by
    let y := R x i.val (.inl (b i)) - R x (p i) (.inl (a i))
    have hq (k : Fin (n+1)) (v : Fin (f k) ⊕ Fin 0) :
        referenceUV_toSquareTorus L (R x k v) = referenceUV_toSquareTorus L (x.2 k v) + x.1 k :=
      referenceUV_squareCellLift_quotient L _
    have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus L (u-v) =
        referenceUV_toSquareTorus L u - referenceUV_toSquareTorus L v :=
      Prod.ext (AddCircle.coe_sub L u.1 v.1) (AddCircle.coe_sub L u.2 v.2)
    have he : referenceUV_toSquareTorus L y = x.1 i.val + (d i x.2 - x.1 (p i)) := by
      dsimp only [y]
      rw [hsub, hq, hq]
      unfold d
      abel
    rw [← he]
    change ‖K i y‖ₑ = ‖K i (referenceUV_squareCellLift L (referenceUV_toSquareTorus L y))‖ₑ
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hCell i y).symm
  let E (x : (Fin (n+1) → G) × X) : ℝ≥0∞ :=
    B * ∏ i : I, F i (x.1 i.val + (d i x.2 - x.1 (p i)))
  have hR : Measurable R := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hv : σ.variation ≤ η.map R := referenceUV_torusRestoreProduct_variation_le L U
  let M := ContinuousLinearMap.mul ℝ ℂ
  have ht : (σ.transpose M).variation = σ.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [M, nnnorm_mul])
  have hQ (x : (Fin (n+1) → G) × X) : ‖D (R x)‖ₑ ≤ E x := by
    simpa only [E, hEdge] using hB (R x)
  change ‖∫ᵛ x, D x ∂[M; σ]‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ x, ‖D x‖ₑ ∂σ.variation := by
      rw [← ht]
      exact VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
    _ ≤ ∫⁻ x, ‖D x‖ₑ ∂η.map R := lintegral_mono' hv le_rfl
    _ ≤ ∫⁻ x, E x ∂η :=
      (lintegral_map_le _ hR.aemeasurable).trans (lintegral_mono hQ)
    _ = _ := by
      have h := referenceUV_rootedTree_haarMass_with_weight
        (volume : Measure G) ν root rank hr p hp d hd F hF (fun _ => B) measurable_const
      change (∫⁻ x, E x ∂η) = _
      rw [h, lintegral_const, show ν Set.univ = ∏ i, (U i).variation Set.univ from
        Measure.pi_univ _]

/-- Each compatible history of the actual centered covariance has a
residual Gram cost and one Haar cost per tree edge. The same estimate
allows a bounded external test on the signed history, including the
vacuum test and the selected pair (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredOccupiedHistory_integral_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B κ : ℝ, 1 ≤ Γ ∧ 0 < B ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c*r →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ∀ [Fact (0 < T)] {n m : ℕ} {f : Fin (n+1) → ℕ}
          (root : Fin (n+1)) (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
          (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
          (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (u k).1) (fun k => (v k).1))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let C (y : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l,
          packet7C3RetainedPositionProbe c L T a (χ h,true) (y (u h).1 (.inl (u h).2))
            (phiIdx l false) *
          (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
          packet7C3RetainedPositionProbe c L T a (ψ k,false) (y (v k).1 (.inl (v k).2))
            (phiIdx l true)
        let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        ∀ (F : X → ℂ) (A : ℝ≥0∞), (∀ y, ‖F y‖ₑ ≤ A) →
          ‖∫ᵛ y, F y * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det) *
              contractionCovarianceProduct (C y) H.val)
            ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
            (A * ENNReal.ofReal ((Γ*r)^(m-n)) * ∏ k, (U k).variation Set.univ) *
              ((volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal ((B/r)^n)) := by
  classical
  obtain ⟨Γ₀, hΓ₀, hGram⟩ := selectedCenteredRestoredResidualIntegral_le P
  obtain ⟨B, κ, κ₀, hB, hκ, hκ₀, hHaar⟩ := selectedCenteredRestoredLine_haarMass_le P
  refine ⟨max 1 Γ₀, B, κ, le_max_left _ _, hB, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T a r hz hp hτ _ n m f root S hS u v χ ψ H U _ X C σ F A hF
  have ht : 0 < t := by dsimp only [t]; exact half_pos (packet7Radius_pos D)
  have hr : 0 < r := by dsimp only [r]; positivity
  let V := {k : Fin (n+1) // k ≠ root}
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let htree : tree.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent tree htree root
  let e := jetKernelOneStepParentLineIndex S hS root
  let left (k : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e k)
  let right (k : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e k)
  let ch (β : Bool) : ℤˣ := if β then 1 else -1
  let M (β : Bool) (q : ℝ × ℝ) :=
    let F := Q.shellMultiplier c j (nativeStepRatio D g j) (ch β)
    F q + τ * (if ch β = w then F q ^ 2 *
      (sourceBilinearPhase q q x - sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x)
      else 0)
  let K (β : Bool) (y : ℝ × ℝ) :=
    -(Q.sqrtDisc : ℂ) / (t : ℂ) * torusProbeKernel c L (M β) (t⁻¹ • y)
  have hK (β : Bool) : Continuous (K β) :=
    continuous_const.mul ((continuous_torusProbeKernel c L (M β)).comp (continuous_const_smul _))
  have hCell (β : Bool) (y : ℝ × ℝ) :
      ‖K β (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖K β y‖ := by
    simp only [K, norm_mul]
    have hc : 2*t = c := by dsimp only [t]; ring
    exact congrArg (‖-(Q.sqrtDisc : ℂ) / (t : ℂ)‖ * ·) (by
      simpa only [hc] using nativeCenteredRestoredSample_norm_cellLift ht hL (M β) y)
  have hMass (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K β (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    refine (lintegral_mono fun y => ?_).trans
      (hHaar i g w (ch β) hL j x τ 0 le_rfl hκ₀.le hz hp hτ)
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact one_le_pow₀ (by linarith [show 0 ≤ dist (r • referenceUV_squareCellLift T y) 0 from dist_nonneg])
  have hNeg (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K β (-referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    have he (y : ReferenceUVSquareTorus T) :
        ‖K β (-referenceUV_squareCellLift T y)‖ₑ =
          ‖K β (referenceUV_squareCellLift T (-y))‖ₑ := by
      have hq (z : ℝ × ℝ) : referenceUV_toSquareTorus T (-z) = -referenceUV_toSquareTorus T z :=
        Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
      rw [← ofReal_norm, ← ofReal_norm, ← hCell β (-referenceUV_squareCellLift T y),
        hq, referenceUV_squareCellLift_quotient]
    simp_rw [he]
    have hinv : MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus T)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (AddCircle T))).prod
        (Measure.measurePreserving_neg (volume : Measure (AddCircle T)))
    have hm : Measurable (fun y : ReferenceUVSquareTorus T =>
        ‖K β (referenceUV_squareCellLift T y)‖ₑ) :=
      (hK β).measurable.enorm.comp (referenceUV_squareCellLift_measurable T)
    exact (hinv.lintegral_comp hm).le.trans (hMass β)
  let R (y : X) := ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det
  have hlength : S.toList.length = n := by
    have h := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at h
    simpa only [Finset.length_toList] using (show S.card = n by omega)
  have hSize : ‖τ‖ * (‖x.1‖ + ‖x.2‖) ≤ 1 := by
    have hwt : 1 ≤ (continuumSourceJetWeight κ r x).toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono
        (show continuumSourceJetWeight κ r x ≠ ⊤ from ENNReal.ofReal_ne_top)
        (one_le_continuumSourceJetWeight hκ.le r x)
    exact (le_mul_of_one_le_right (by positivity) hwt).trans (by rwa [mul_assoc])
  have hR (y : X) : ‖R y‖ₑ ≤ ENNReal.ofReal ((max 1 Γ₀*r)^(m-n)) := by
    have hy := hGram i g w hL j x τ hz hp hSize χ ψ
      (fun k => y (u k).1 (.inl (u k).2)) (fun k => y (v k).1 (.inl (v k).2))
      S (fun k => (u k).1) (fun k => (v k).1) H.val
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← hlength]
    exact hy.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le) _)
  let ul (y : X) (k : Fin m) := y (u k).1 (.inl (u k).2)
  let vl (y : X) (k : Fin m) := y (v k).1 (.inl (v k).2)
  have hentry (y : X) (h k : Fin m) :
      C y h k = if χ h = ψ k then K (χ h) (vl y k-ul y h) else 0 :=
    nativeCenteredRetainedProbe_contract D g w hL j x τ (χ h) (ψ k) (ul y h) (vl y k)
  have hslot (k : V) : ∃ (l : Fin (f (p k))) (q : Fin (f k.val)) (flip : Bool),
      ∀ y : X, ‖C y (left k) (right k)‖ₑ ≤
        ‖K (χ (left k)) (if flip then -(y k.val (.inl q)-y (p k) (.inl l))
          else y k.val (.inl q)-y (p k) (.inl l))‖ₑ := by
    have he : s((u (left k)).1, (v (right k)).1) = s(k.val, p k) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H k
    have hb (y : X) : ‖C y (left k) (right k)‖ₑ ≤
        ‖K (χ (left k)) (vl y (right k)-ul y (left k))‖ₑ := by
      rw [hentry]
      split <;> simp
    rcases Sym2.eq_iff.mp he with ⟨hblack,hwhite⟩ | ⟨hblack,hwhite⟩
    · refine ⟨hwhite ▸ (v (right k)).2, hblack ▸ (u (left k)).2, true, fun y => (hb y).trans_eq ?_⟩
      unfold ul vl
      generalize u (left k) = u₀ at hblack ⊢
      generalize v (right k) = v₀ at hwhite ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hblack hwhite
      subst u' v'
      simp only [↓reduceIte, neg_sub]
    · refine ⟨hblack ▸ (u (left k)).2, hwhite ▸ (v (right k)).2, false, fun y => (hb y).trans_eq ?_⟩
      unfold ul vl
      generalize u (left k) = u₀ at hblack ⊢
      generalize v (right k) = v₀ at hwhite ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hblack hwhite
      subst u' v'
      rfl
  choose l q flip hslot using hslot
  let J (k : V) (y : ℝ × ℝ) := K (χ (left k)) (if flip k then -y else y)
  have hJ (k : V) : Continuous (J k) := by
    unfold J
    split <;> first | exact (hK _).comp continuous_neg | exact hK _
  have hJcell (k : V) (y : ℝ × ℝ) :
      ‖J k (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖J k y‖ := by
    unfold J
    split_ifs
    · have hq (z : ℝ × ℝ) : referenceUV_toSquareTorus T (-z) = -referenceUV_toSquareTorus T z :=
        Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
      rw [← hCell (χ (left k)) (-referenceUV_squareCellLift T (referenceUV_toSquareTorus T y)),
        ← hCell (χ (left k)) (-y), hq, hq, referenceUV_squareCellLift_quotient]
    · exact hCell _ _
  have hJmass (k : V) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖J k (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    unfold J
    by_cases hk : flip k
    · simpa only [if_pos hk] using hNeg (χ (left k))
    · simpa only [if_neg hk] using hMass (χ (left k))
  have hLines (y : X) : ‖contractionCovarianceProduct (C y) H.val‖ₑ ≤
      ∏ k : V, ‖J k (y k.val (.inl (q k)) - y (p k) (.inl (l k)))‖ₑ := by
    rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
      ENNReal.ofReal ‖C y (jetKernelOneStepHistoryBlackEmbedding H.val k)
        (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
    exact Finset.prod_le_prod' fun k _ => by simpa only [left,right,ofReal_norm,J] using hslot k y
  have hRank (k : Fin (n+1)) (hk : k ≠ root) : tree.dist root root < tree.dist k root := by
    rw [SimpleGraph.dist_self]
    exact htree.pos_dist_of_ne hk
  have h := restoredTree_integral_le T root (fun k => tree.dist k root) hRank
    p (renormalizedAnchorParent_decreases tree htree root) l q J hJ hJcell U
    (fun y => F y * (R y * contractionCovarianceProduct (C y) H.val))
    (A * ENNReal.ofReal ((max 1 Γ₀*r)^(m-n))) (fun y => by
      simp only [enorm_mul, mul_assoc]
      exact mul_le_mul' (hF y) (mul_le_mul' (hR y) (hLines y)))
  refine h.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  calc
    _ ≤ ∏ _ : V, ENNReal.ofReal (B/r) := Finset.prod_le_prod' fun k _ => hJmass k
    _ = ENNReal.ofReal ((B/r)^n) := by
      have hv : Fintype.card V = n := by
        calc
          _ = Fintype.card (Fin S.toList.length) := Fintype.card_congr e
          _ = n := by simp [hlength]
      rw [Finset.prod_const, Finset.card_univ, hv, ENNReal.ofReal_pow (by positivity)]

end TiltedIsing.Impl.Reference.Packet7R1
