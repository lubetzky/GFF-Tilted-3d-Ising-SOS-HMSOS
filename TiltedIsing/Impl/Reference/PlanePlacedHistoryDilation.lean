-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePlacedPushforwardDilation
public import TiltedIsing.Impl.Reference.PlaneHistoryDilation
public import TiltedIsing.Impl.Reference.PlaneCoefficientProductDilation
import Mathlib.Tactic

/-! # Dyadic transport of the full pinned coefficient of one plane Wick history -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At a common prescribed ratio, the pinned plane coefficient at the
later shell maps to its earlier-shell counterpart on halved incoming
blocks. The scalar counts the BBF lines and their occurrence derivatives,
as well as the Jacobian for the selected tree displacements. -/
theorem nativePositionPlacedHistoryRow_half_atRatio
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ < 1) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let E : Y ≃ᵐ Y := MeasurableEquiv.piCongrRight fun _ =>
      (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
    let G (k : ℕ) : NativePositionShellGeometry := {
      covariance := nativeSquarePlanarPlacementCovarianceAtRatio D z k
      translations := fun _ => volume
      reanchor := referenceUV_reanchor
      phase := fun _ _ => 1 }
    let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
    let d (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
    let e (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
    let density (k : ℕ) (p : Y × X) := nativePositionHistoryDensity A
      ((G k).covariance χ ψ (fun i => pos p (pick (.inl i)))
        (fun i => pos p (pick (.inr (.inl i)))) d e) H.1.val H.2.val
    let c := (1/2 : ℂ)^(q + (∑ i, ((d i).count 0 + (d i).count 1)) +
      ∑ i, ((e i).count 0 + (e i).count 1))
    let μ := referenceUV_coefficientProduct U
    Measurable (density (j+1)) → Measurable (density j) →
    Integrable (fun p => factor * density (j+1) p) (μ.variation.prod volume) →
    Integrable (fun p => (factor*c) * density j p) ((μ.map E).variation.prod volume) →
    (nativePositionPlacedHistoryRow (G (j+1)) A pick H root χ ψ dirs keepSource anchor U factor).map
        (fun x => (1/2 : ℝ) • x) =
      (4 : ℝ)^H.1.val.toList.length •
        nativePositionPlacedHistoryRow (G j) A pick H root χ ψ dirs keepSource anchor
          (fun i => (U i).map (fun x => (1/2 : ℝ) • x)) (factor*c) := by
  intro Y X E G placed pos d e density c μ hDN hDO hIN hIO
  let Out := (Fin t ⊕ Fin m) → ℝ × ℝ
  let out (p : Y × X) : Out := Sum.elim (fun i => pos p (pick (.inr (.inr i))))
    (fun i => placed p (keepSource i).1 (.inr (keepSource i).2))
  let keep (p : Y × X) := referenceUV_reanchor anchor (out p)
  let half (x : Out) := (1/2 : ℝ) • x
  have hPlaced : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l =>
      let k := pick (.inr (.inr l))
      exact (measurable_pi_apply (.inl k.2 : Fin (f k.1) ⊕ Fin (src k.1))).comp
        ((measurable_pi_apply k.1).comp hPlaced)
    | inr l =>
      let k := keepSource l
      exact (measurable_pi_apply (.inr k.2 : Fin (f k.1) ⊕ Fin (src k.1))).comp
        ((measurable_pi_apply k.1).comp hPlaced)
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
  have hHalf : Measurable half := by
    dsimp only [half]
    fun_prop
  have hPlacement (y : Y) (x : X) :
      placed (E y, (1/2 : ℝ) • x) = fun i l => (1/2 : ℝ) • placed (y,x) i l :=
    nativePositionHistoryPlacement_smul A pick H root y x (1/2)
  have hRetained (y : Y) (x : X) : half (keep (y,x)) = keep (E y, (1/2 : ℝ) • x) := by
    have hOutScale (l : Fin t ⊕ Fin m) :
        out (E y, (1/2 : ℝ) • x) l = (1/2 : ℝ) • out (y,x) l := by
      cases l <;> simp only [out, pos, Sum.elim_inl, Sum.elim_inr, hPlacement]
    funext l
    change (1/2 : ℝ) • (out (y,x) l - out (y,x) anchor) = _
    simp only [keep, referenceUV_reanchor, hOutScale, smul_sub]
  have hDensity (y : Y) (x : X) :
      factor * density (j+1) (y,x) = (factor*c) * density j (E y, (1/2 : ℝ) • x) := by
    dsimp only [density, G, pos]
    simp only [hPlacement]
    rw [nativePositionHistoryDensity_succ_atRatio A H.1.val H.2.val D z j hz,
      ← mul_assoc]
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hProd : referenceUV_coefficientProduct (fun i => (U i).map (fun x => (1/2 : ℝ) • x)) =
      μ.map E := by
    change _ = (referenceUV_coefficientProduct U).map (fun (x : Y) i => (1/2 : ℝ) • x i)
    simpa only [one_smul, Finset.prod_const_one] using referenceUV_coefficientProduct_scaled_maps U
      (fun _ x => (1/2 : ℝ) • x) (fun _ => by fun_prop) (fun _ => 1)
  have h := pinnedHistoryPushforward_half μ E half hHalf
    (fun p => factor * density (j+1) p) (fun p => (factor*c) * density j p) keep keep
    (measurable_const.mul hDN) (measurable_const.mul hDO) hKeep hKeep hIN hIO hDensity hRetained
  simpa only [nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
    G, one_mul, ← hProd] using h

/-- Engineering rescalings of the incoming blocks factor out of the
signed placed measure as the product of the individual rescalings. -/
theorem pinnedHistoryPushforward_real_smul_blocks
    {n : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (m : Measure Y) [SigmaFinite m]
    (density : (∀ i, X i) × Y → ℂ) (hD : Measurable density)
    (hInt : Integrable density ((referenceUV_coefficientProduct U).variation.prod m))
    (keep : (∀ i, X i) × Y → Z) (hKeep : Measurable keep) (a : Fin n → ℝ) :
    pinnedHistoryPushforward (referenceUV_coefficientProduct (fun i => a i • U i)) m density keep =
      (∏ i, a i) • pinnedHistoryPushforward (referenceUV_coefficientProduct U) m density keep := by
  let μ := referenceUV_coefficientProduct U
  have hScale :
      referenceUV_coefficientProduct (fun i => a i • U i) = (∏ i, a i) • μ := by
    have h := referenceUV_coefficientProduct_scaled_maps U (fun _ => id)
      (fun _ => measurable_id) (fun i => (a i : ℂ))
    have hMap : (fun (x : ∀ i, X i) i => id (x i)) = id := rfl
    rw [hMap, VectorMeasure.map_id, ← Complex.ofReal_prod] at h
    simp only [VectorMeasure.map_id] at h
    exact h
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  rw [hScale]
  exact pinnedHistoryPushforward_real_smul μ m density hD hInt keep hKeep _

end TiltedIsing.Impl.Reference.Packet7R1
