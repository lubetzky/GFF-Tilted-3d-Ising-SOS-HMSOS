-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceRootedBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreePinned
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong

/-! # Summation over the pinned short fibre prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Sum the actual small-tuple prices using the corresponding positive-degree
rooted history estimate. Each extended history keeps the price's chosen pin. -/
theorem uvSectionS8ShortPinnedPrice_tsum_le_of_rooted
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape}
    (mass : HexCoord → ℝ) (hm₀ : ∀ z, 0 ≤ mass z) (hm : Summable mass)
    (activity : TorusFirstTreesInput T
      (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)) → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    {θ K u : ℝ} (hθ : 0 ≤ θ) (hK : 1 ≤ K) (hu : 0 < u) (δ B : ℝ≥0∞)
    (hRoot : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((θ * K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        activity p) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ)
    (pin : ∀ k (z : UVSmallTupleCarrier F T k), Fin z.2.val.degree) :
    let G := ENNReal.ofReal K * (2 * ENNReal.ofReal (4 * ∑' z, mass z))
    (∑' k : ℕ, ∑' z : UVSmallTupleCarrier F T k,
      uvSectionS8ShortPinnedPrice mass activity leg θ K B z (pin k z)) ≤
      B * ((δ / (1 - 4 * (G * δ / ENNReal.ofReal u))) * ∑' x, leg x) := by
  intro G
  let J := Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)
  let H (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) := {h : UVNativeTupleHistory P // 0 < h.degree}
  let S := Σ k : ℕ, UVSmallTupleCarrier F T k
  let U := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J, H k P
  let inputs (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern F T) :
      Fin (k+1) → TorusFirstTreesInput T J := fun i => .inl (q i).val
  let incl (j : S) : U := ⟨j.1, inputs j.1 j.2.1, j.2.2⟩
  have hincl : Function.Injective incl := by
    rintro ⟨k,q,h⟩ ⟨k',q',h'⟩ he
    have hk : k = k' := congrArg Sigma.fst he
    subst k'
    have hp : (⟨inputs k q, h⟩ : Σ P, H k P) = ⟨inputs k q', h'⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hq := congrArg Sigma.fst hp
    have hqq : q = q' := funext fun i => Subtype.ext (Sum.inl.inj (congrFun hq i))
    subst q'
    exact congrArg (fun a : H k (inputs k q) => (⟨k,q,a⟩ : S))
      (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)
  let mark (j : U) : Fin j.2.2.val.degree :=
    if h : ∃ i, incl i = j then
      (congrArg (fun z : U => z.2.2.val.degree) h.choose_spec) ▸ pin h.choose.1 h.choose.2
    else ⟨0, j.2.2.property⟩
  have hmark (j : S) : mark (incl j) = pin j.1 j.2 := by
    have h : ∃ i, incl i = incl j := ⟨j,rfl⟩
    have he : h.choose = j := hincl h.choose_spec
    have hcongr (u v : S) (e : u = v) : HEq (pin u.1 u.2) (pin v.1 v.2) := by cases e; rfl
    have hcast {m n : ℕ} (e : m = n) (x : Fin m) : HEq (e ▸ x : Fin n) x := by
      subst n
      rfl
    simp only [mark, dite_eq_left h]
    exact eq_of_heq ((hcast _ _).trans (hcongr _ _ he))
  let C (i l : Fin (Fintype.card X[T])) :=
    (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T l) : ℂ)
  let row (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) (h : H k P) :=
    B * ((h.val.selectedMass 0 C * (ENNReal.ofReal (K^(k+h.val.degree/2)) * ∏ i, activity (P i))) /
      ((k+1).factorial : ℝ≥0∞))
  let val (j : U) := ENNReal.ofReal (θ ^ j.2.2.val.degree) * row j.1 j.2.1 j.2.2 *
    leg (j.2.2.val.emitter (mark j)).2
  have hv (j : S) : uvSectionS8ShortPinnedPrice mass activity leg θ K B j.2 (pin j.1 j.2) =
      val (incl j) := by
    unfold val
    rw [hmark]
    unfold uvSectionS8ShortPinnedPrice
    dsimp only [incl, inputs, row, C]
    simp only [mul_assoc]
  calc
    _ = ∑' j : S, val (incl j) := by
      rw [ENNReal.tsum_sigma']
      exact tsum_congr fun k => tsum_congr fun z => hv ⟨k,z⟩
    _ ≤ ∑' j : U, val j := ENNReal.tsum_comp_le_tsum_of_injective hincl val
    _ ≤ _ := by
      unfold U
      rw [ENNReal.tsum_sigma']
      simp_rw [ENNReal.tsum_sigma']
      exact uvNativeTuple_positiveDegreePinnedMass_le_of_historyPrices mass hm₀ hm activity
        hθ hK hu δ B leg hRoot (fun k P h => mark ⟨k,P,h⟩) row (fun _ _ _ => le_rfl)

/-- The sum of the physical pinned prices carries a uniform moving-scale
factor after the short slot reserve and the branching margin are spent. -/
theorem uvSectionS8ShortPinnedPrice_tsum_le_movingScale
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    {K p Cd cd θ K₀ η L E : ℝ} (hK : 1 ≤ K) (hp : 0 < p) (hCd : 0 < Cd) (hcd : 0 < cd)
    (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3 * p / 32) * F.c₀)
    (hθ : 0 ≤ θ) (hK₀ : 1 ≤ K₀) (hreserve : θ * K₀ ≤ η) (hL : 0 ≤ L) (hE : 0 < E) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ᶠ β : ℝ in atTop, ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        {P : VacuumPacketOneMember W support s b} (d : UVSectionS8PhysicalDatum (F.slice β) P β),
        N ≤ d.T.scale →
        ∀ (mass : HexCoord → ℝ), (∀ z, 0 ≤ mass z) → Summable mass → (∑' z, mass z) ≤ L →
        ∀ (leg : QuotientHexVertex (rgPeriodLattice d.T.basis) → ℝ≥0∞),
        (∑' x, leg x) ≤ ENNReal.ofReal E →
        ∀ (B : ℝ≥0∞) (pin : ∀ k (z : UVSmallTupleCarrier (F.slice β) d.T k), Fin z.2.val.degree),
          (∑' k : ℕ, ∑' z : UVSmallTupleCarrier (F.slice β) d.T k,
            uvSectionS8ShortPinnedPrice mass (uvShortProjectedActivity η
              (uvSectionS8ShortPressureActivity d K p)) leg θ K₀ B z (pin k z)) ≤
            B * ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) := by
  let u := p / 16
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨C, N, hC, hRoot⟩ := uvSectionS8ShortPressureActivity_rootedCap F W hK hp hCd hcdt hcdf
  have hG₀ : 0 ≤ K₀ * (2 * (4 * L)) := by positivity [zero_le_one.trans hK₀]
  have hDen := uvPrincipal_rootedActivity_denominator_eventually (Cd := Cd) (C := C) hcd hu hG₀
  refine ⟨2 * C * E, N, by positivity, ?_⟩
  filter_upwards [hRoot, hDen] with β hRoot hDen
  intro support s b P d hN mass hm₀ hm hMass leg hLeg B pin
  let δ := ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β)
  let A := uvSectionS8ShortPressureActivity d K p
  let G := ENNReal.ofReal K₀ * (2 * ENNReal.ofReal (4 * ∑' z, mass z))
  have hRoots := uvShortProjectedActivity_rootedCap_of_chartCap A hreserve δ (hRoot d hN)
  have hG : G ≤ ENNReal.ofReal (K₀ * (2 * (4 * L))) := by
    unfold G
    rw [ENNReal.ofReal_mul (zero_le_one.trans hK₀),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMass (by norm_num))))
  have hHalf := hDen G δ hG le_rfl
  refine (uvSectionS8ShortPinnedPrice_tsum_le_of_rooted mass hm₀ hm _ leg hθ hK₀ hu δ B hRoots pin).trans ?_
  apply mul_le_mul' le_rfl
  exact uvPrincipal_rootedActivity_normalize hC.le (by unfold coefficientRgMovingScale; positivity)
    le_rfl hLeg hHalf

/-- Convert the physical systole factor to the common torus-scale rate
used by the finite-fibre summation. -/
theorem uvSectionS8Short_movingScaleBudget_le_of_shape
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    {H a sc B C D : ℝ} (hH : F.shapeConstant ≤ H) (ha : 0 ≤ a)
    (hsc : 0 ≤ sc) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ENNReal.ofReal (B / sc ^ 2 *
      Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole T / 4))))) *
      ENNReal.ofReal (C * D) ≤
    ENNReal.ofReal ((2 * (B / sc ^ 2 * C)) * D *
      Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (T.scale * sc)) / 2) := by
  have hH₀ := F.shapeConstant_pos.trans_le hH
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (vacuumTreeSystole_quarter_ge F hT hH) hsc)
  have heq : (a / 2) * Real.sqrt (sc * ((T.scale : ℝ) / (24 * H))) =
      a / (2 * Real.sqrt (24 * H)) * Real.sqrt (T.scale * sc) := by
    rw [show sc * ((T.scale : ℝ) / (24 * H)) = (T.scale * sc) / (24 * H) by ring,
      Real.sqrt_div (by positivity)]
    ring
  have hExp : Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) ≤
      Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (T.scale * sc)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← heq]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  rw [← ENNReal.ofReal_mul (show 0 ≤ B / sc ^ 2 *
    Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (B / sc ^ 2 *
        Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (T.scale * sc))) * (C * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
