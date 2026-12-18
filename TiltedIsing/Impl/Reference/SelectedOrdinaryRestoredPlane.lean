-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryHistoryPlane
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusLimit
public import TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Total-variation transport of restored ordinary coefficients -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed coefficient of a restored history, characterized by its
finite-period tests, converges in variation as a measure on the retained
slots. The signed wrap and scaled covariance enter the same measure as
the normalized finite-shell word. -/
theorem nativeOrdinaryRestoredHistory_coefficients_tendsto
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q n d : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hn : Even n)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → ℤˣ)
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (anchor : Fin n ⊕ Fin 0)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)) :
    let Q := packet7C3Parameters D
    let t := packet7InitialRadius D/2
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let X := Fin S.toList.length → ℝ × ℝ
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (y : Y) (z : X) := continuumTreeTranslation root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 (fun i => t • z (k i)) (off y)
    let pos (y : Y) (z : X) (l : Fin q ⊕ (Fin q ⊕ Fin n)) :=
      y (pick l).1 (.inl (pick l).2) + Z y z (pick l).1
    let out (y : Y) (z : X) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
      Sum.elim (fun l => pos y z (.inr (.inr l))) Fin.elim0
    let Ω := (Fin n ⊕ Fin 0) → ℝ × ℝ
    ∃ (ν : ℝ → VectorMeasure Ω ℂ) (νplane : VectorMeasure Ω ℂ),
      (∀ L, IsFiniteMeasure (ν L).variation) ∧ IsFiniteMeasure νplane.variation ∧
      Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < t*L)] (F : Ω → ℂ), Measurable F →
        ∀ M : ℝ, (∀ y, ‖F y‖ ≤ M) →
          (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν L]) =
            (((t*L : ℝ) : ℂ)^2)⁻¹ * ∫ᵛ y,
              nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor F y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (t*L) (U L i))] := by
  classical
  intro Q t S J hJ I p k b w Y X off fwd Z pos out Ω
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  let B (y : Y) (z : X) (a : Fin q) := t⁻¹ • pos y z (.inl a)
  let E (y : Y) (z : X) (a : Fin q) := t⁻¹ • pos y z (.inr (.inl a))
  have hpos (a : Fin q ⊕ (Fin q ⊕ Fin n)) :
      Measurable (fun v : Y × X => pos v.1 v.2 a) := by
    have hslot (k' : Σ l, Fin (f l)) : Measurable (fun y : Y => y k'.1 (.inl k'.2)) :=
      (measurable_pi_apply (Sum.inl k'.2 : Fin (f k'.1) ⊕ Fin 0)).comp (measurable_pi_apply k'.1)
    have ho (i : I) : Measurable (fun y : Y => off y i) := (hslot (b i)).sub (hslot (w i))
    have hZ : Measurable fun v : Y × X => Z v.1 v.2 := by
      exact Measurable.of_eval fun l => continuumTreeTranslation_measurable root
        (fun i => J.dist i root) p (renormalizedAnchorParent_decreases J hJ root) fwd
        (fun _ => 0) measurable_const _ _
        (fun i => ((measurable_pi_apply (k i)).comp measurable_snd).const_smul t)
        (fun i => (ho i).comp measurable_fst) l
    exact ((hslot (pick a)).comp measurable_fst).add ((measurable_pi_apply (pick a).1).comp hZ)
  have hOut : Measurable (fun v : Y × X => out v.1 v.2) := by
    apply Measurable.of_eval
    rintro (l|l)
    · exact hpos (.inr (.inr l))
    · exact Fin.elim0 l
  have hδ (v : Y × X) (e₀ : Fin S.toList.length) :
      B v.1 v.2 (jetKernelOneStepHistoryBlackEmbedding H.2.val e₀) -
      E v.1 v.2 (jetKernelOneStepHistoryWhiteEmbedding H.2.val e₀) = v.2 e₀ := by
    obtain ⟨l,rfl⟩ := k.surjective e₀
    have hEnds : ((b l).1 = l.val ∧ (w l).1 = p l) ∨
        ((b l).1 = p l ∧ (w l).1 = l.val) := by
      have h := Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
        A.blackVertex A.whiteVertex H.2 l)
      simpa only [hb, hw, b, w] using h
    have he := continuumTreeTranslation_difference root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0
      (fun i => t • v.2 (k i)) (off v.1) l
    change (if fwd l then Z v.1 v.2 l.val + (off v.1 l - Z v.1 v.2 (p l))
      else Z v.1 v.2 (p l) + (off v.1 l - Z v.1 v.2 l.val)) = _ at he
    have hpos' : pos v.1 v.2 (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k l))) -
        pos v.1 v.2 (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k l)))) =
          t • v.2 (k l) := by
      rcases hEnds with ⟨hb',hw'⟩ | ⟨hb',hw'⟩
      · have hs : fwd l = true := by simp [fwd, hb']
        simp only [hs, ite_true] at he
        rw [← he]
        change (v.1 (b l).1 (.inl (b l).2) + Z v.1 v.2 (b l).1) -
          (v.1 (w l).1 (.inl (w l).2) + Z v.1 v.2 (w l).1) = _
        simp only [off]
        rw [show Z v.1 v.2 (b l).1 = Z v.1 v.2 l.val from congrArg (Z v.1 v.2) hb',
          show Z v.1 v.2 (w l).1 = Z v.1 v.2 (p l) from congrArg (Z v.1 v.2) hw']
        abel
      · have hne : (b l).1 ≠ l.val := hb'.trans_ne (renormalizedAnchorParent_adj J hJ root l).ne.symm
        have hs : fwd l = false := decide_eq_false_iff_not.mpr hne
        simp only [hs, Bool.false_eq_true, ite_false] at he
        rw [← he]
        change (v.1 (b l).1 (.inl (b l).2) + Z v.1 v.2 (b l).1) -
          (v.1 (w l).1 (.inl (w l).2) + Z v.1 v.2 (w l).1) = _
        simp only [off]
        rw [show Z v.1 v.2 (b l).1 = Z v.1 v.2 (p l) from congrArg (Z v.1 v.2) hb',
          show Z v.1 v.2 (w l).1 = Z v.1 v.2 l.val from congrArg (Z v.1 v.2) hw']
        abel
    dsimp only [B, E]
    rw [← smul_sub, hpos', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  let c : ℂ := (t : ℂ)^(2*S.toList.length) * (-(Q.sqrtDisc : ℂ)/(t : ℂ))^q
  let T (L : ℝ) := t*L
  let sign (L : ℝ) (v : Y × X) :=
    if hT : 0 < T L then
      letI : Fact (0 < T L) := ⟨hT⟩
      c * referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out v.1 v.2))
    else 0
  let keep (L : ℝ) (v : Y × X) :=
    if hT : 0 < T L then
      letI : Fact (0 < T L) := ⟨hT⟩
      referenceUV_wrapReanchor (T L) anchor (out v.1 v.2)
    else 0
  let B' (v : Y × X) (i : Fin q) := (χ i, B v.1 v.2 i)
  let E' (v : Y × X) (i : Fin q) := (ψ i, E v.1 v.2 i)
  let D₀ (L : ℝ) (v : Y × X) := referenceUV_markedDensity A id id e
    (nativeReceivingPlacementCovariance D g j L (B' v) (E' v)) u S H.2.val
  let central (L : ℝ) := {v : Y × X | ‖v.2‖ ≤ L/2}
  let DL (L : ℝ) := (central L).indicator fun v => sign L v * D₀ L v
  let Dplane (v : Y × X) := c * referenceUV_markedDensity A id id e
    (absorbedPlanarShellCovariance Q (packet7InitialRadius D) j (nativeStepRatio D g j)
      (B' v) (E' v)) u S H.2.val
  let keepPlane (v : Y × X) (l : Fin n ⊕ Fin 0) := out v.1 v.2 l - out v.1 v.2 anchor
  let m := Measure.pi (fun _ : Fin S.toList.length => (volume : Measure (ℝ × ℝ)))
  let raw (L : ℝ) := pinnedHistoryPushforward (referenceUV_coefficientProduct (U L)) m (DL L) (keep L)
  let νplane := pinnedHistoryPushforward (referenceUV_coefficientProduct V) m Dplane keepPlane
  have h := nativeOrdinaryHistory_pinnedCoefficient_pair_tendsto D g j hz U V hU
    A e u S H.1.property H.2.val χ ψ t ht c anchor (fun v => B v.1 v.2)
    (fun v => E v.1 v.2) (fun v => out v.1 v.2)
    (fun i => (hpos (.inl i)).const_smul t⁻¹) (fun i => (hpos (.inr (.inl i))).const_smul t⁻¹)
    hOut hδ
  have hlim : Tendsto (fun L => VectorMeasure.etvDist (raw L) νplane) atTop (𝓝 0) := h.1
  have hplane : IsFiniteMeasure νplane.variation := h.2.1
  let ν (L : ℝ) := if IsFiniteMeasure (raw L).variation then raw L else 0
  have hν (L : ℝ) : IsFiniteMeasure (ν L).variation := by
    dsimp only [ν]
    split_ifs with hf
    · exact hf
    · rw [VectorMeasure.variation_zero]
      infer_instance
  refine ⟨ν,νplane,hν,hplane, hlim.congr' ?_, ?_⟩
  · filter_upwards [h.2.2] with L hL
    rw [show ν L = raw L from ite_eq_left hL.1]
  · filter_upwards [h.2.2, eventually_gt_atTop (0 : ℝ)] with L hL hposL
    intro hT F hF M hM
    rw [show ν L = raw L from ite_eq_left hL.1]
    have hread :
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; raw L]) =
          ∫ᵛ y, (∫ z, F (keep L (y,z)) * DL L (y,z) ∂m)
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (U L)] :=
      hL.2 F hF M hM
    rw [hread]
    refine Eq.trans ?_ (nativeCenteredProjectedRestoredWordTest_pair_eq_oriented D g j hz hf hn
      A e u pick χ ψ H root anchor F hF M hM (U L) L hposL)
    congr 1
    funext y
    change (∫ z, F (keep L (y,z)) * DL L (y,z) ∂m) =
      c * ∫ z : X in {z | ‖z‖ ≤ L/2}, (referenceUV_liftSign
        (referenceUV_wrapImages (T L) anchor (out y z)) *
        F (referenceUV_wrapReanchor (T L) anchor (out y z))) * D₀ L (y,z) ∂m
    rw [← integral_const_mul,
      ← integral_indicator (measurableSet_le continuous_norm.measurable measurable_const)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz' : ‖z‖ ≤ L/2
    · have hp : (y,z) ∈ central L := hz'
      have hp' : z ∈ {z : X | ‖z‖ ≤ L/2} := hz'
      rw [indicator_of_mem hp']
      have hTL : 0 < T L := hT.out
      simp only [DL, indicator_of_mem hp, sign, keep, dite_eq_left hTL]
      change _ = c * (referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out y z)) *
        F (referenceUV_wrapReanchor (T L) anchor (out y z)) * D₀ L (y,z))
      ring
    · have hp : (y,z) ∉ central L := hz'
      have hp' : z ∉ {z : X | ‖z‖ ≤ L/2} := hz'
      rw [indicator_of_notMem hp']
      simp only [DL, indicator_of_notMem hp, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
