-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceCommonPeriods
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSourceFactors
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # Source transport for the embedded part of one rooted ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Move a physical interaction or free edge to its specified planar lift. -/
@[expose] noncomputable def lastModeUVTranslateInput (d : HexCoord) :
    TorusFirstTreesPlanarInput → TorusFirstTreesPlanarInput
  | .inl P => .inl (firstBulkTranslatePattern d P)
  | .inr e => .inr ⟨rgTranslatePlanarEdge d e.val, honeycomb_translate_adj d e.property.1, e.property.2⟩

theorem lastModeUVTranslateInput_support (d : HexCoord) (p : TorusFirstTreesPlanarInput) :
    (lastModeUVTranslateInput d p).support = p.support.image (translateHex d) := by
  cases p with
  | inl P =>
    exact firstBulkPlanarSupport_translate P (firstBulkTranslatePattern d P) d
      (firstBulkTranslatePattern_set d P)
  | inr e =>
    change {translateHex d e.val.1, translateHex d e.val.2} =
      ({e.val.1, e.val.2} : Finset HexVertex).image (translateHex d)
    rw [Finset.image_insert, Finset.image_singleton]

theorem lastModeUVTranslateInput_injOn (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (p : TorusFirstTreesPlanarInput)
    (h : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      ((lastModeUVTranslateInput d.val p).support : Set HexVertex) := by
  rw [lastModeUVTranslateInput_support]
  intro a ha b hb hab
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  apply congrArg (translateHex d.val)
  apply h ha₀ hb₀
  obtain ⟨hperiod, hcolour⟩ := (quotientHex_eq_iff _ _ _).mp hab
  exact (quotientHex_eq_iff _ _ _).mpr
    ⟨by simpa only [translateHex, add_sub_add_right_eq_sub] using hperiod, hcolour⟩

theorem lastModeUVTranslateInput_project (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (p : TorusFirstTreesPlanarInput)
    (h : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    (lastModeUVTranslateInput d.val p).project T (lastModeUVTranslateInput_injOn T d p h) =
      p.project T h := by
  cases p with
  | inl P =>
    let P' := firstBulkTranslatePattern d.val P
    have hP : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex) := h
    have hP' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P' : Set HexVertex) :=
      lastModeUVTranslateInput_injOn T d (.inl P) h
    apply congrArg Sum.inl
    apply Subtype.ext
    exact (torusFirstStep_projectPlanarPattern_edges T P' hP').trans
      ((torusFirstStep_periodTranslate_edgeImage T d P).trans
        (torusFirstStep_projectPlanarPattern_edges T P hP).symm)
  | inr e =>
    exact congrArg Sum.inr (torusFirstStep_periodTranslate_edgeOrbit T d e.val e.property.2)

theorem lastModeUVCommonPeriodSource_eq_translate
    {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput) (E : Finset TorusFirstTreesPlanarSourceEdge)
    (A : E → ℂ) (d : HexCoord) :
    lastModeUVCommonPeriodSource p E A d = ∏ v, (lastModeUVTranslateInput d (p v)).sourceFactor E A := by
  unfold lastModeUVCommonPeriodSource
  apply Finset.prod_congr rfl
  intro v _
  cases hp : p v with
  | inl P =>
    simp only [Sum.elim_inl, lastModeUVTranslateInput, TorusFirstTreesPlanarInput.sourceFactor,
      rgPlanarPatternSourceMultiplier]
    change (∏ e ∈ hmsosRgPlanarEdges P, Complex.exp
      (torusFirstTreesPlanarSource E A (rgTranslatePlanarEdge d e))) =
      ∏ e ∈ hmsosRgPlanarEdges (firstBulkTranslatePattern d P), Complex.exp (torusFirstTreesPlanarSource E A e)
    rw [firstBulkTranslatePattern_edges, Finset.prod_image]
    exact fun _ _ _ _ h => Prod.ext (translateHex_injective d (congrArg Prod.fst h))
      (translateHex_injective d (congrArg Prod.snd h))
  | inr e => rfl

/-- The folded physical source increment has the incidence coefficient
used in the regular fibre sum. The projection and planar evaluations
are centred before taking their difference. The free weights retain the
actual source factors, and joint embedding forces exact transport
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUVCommonPeriodSource_transport
    {n : ℕ} (T : RGTorusShape) (E : Finset TorusFirstTreesPlanarSourceEdge)
    (A : E → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ f, ‖A f‖ ≤ ρ)
    (hE : Function.Injective (fun f : E => rgPlanarEdgeOrbit T f.val.val))
    (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (embedded : Prop) :
    let q v := (p v).project T (hi v)
    let atSource (B : E → ℂ) := torusFirstTreesProjectedSource T E B
    let torus (B : E → ℂ) := ∏ v, (q v).elim (fun P => rgTorusPatternSourceMultiplier P (atSource B))
      (fun e => Complex.exp (atSource B e) - 1)
    let source := torus A - torus 0
    let Δ (d : rgPeriodLattice T.basis) :=
      lastModeUVCommonPeriodSource p E A d.val - lastModeUVCommonPeriodSource p E 0 d.val
    let transported := @ite ℂ embedded (Classical.propDecidable embedded) (∑' d, Δ d) 0
    let cost v := (q v).elim (fun P => Real.exp (ρ * P.val.card))
      (fun e => ‖Complex.exp (atSource A e) - 1‖)
    let mass := ∏ v, cost v
    ‖source‖ ≤ mass ∧
      ‖source - transported‖ ≤ ((n : ℝ) * E.card + 2) * mass ∧
      (∀ (V : Finset HexVertex) (hp : ∀ v, (p v).support ⊆ V),
        (∀ e ∈ E, e.val.1 ∈ V ∧ e.val.2 ∈ V) →
        Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex) →
        embedded → source = transported) := by
  intro q atSource torus source Δ transported cost mass
  obtain ⟨hsource, _⟩ := lastMode_movingVacuum_centeredSource_le_of_injectiveSources T E A ρ hρ hA hE p hi
  change ‖source‖ ≤ mass at hsource
  refine ⟨hsource, ?_, ?_⟩
  · have hmass : 0 ≤ mass := (norm_nonneg _).trans hsource
    by_cases he : embedded
    · have hΔ (d : rgPeriodLattice T.basis) : ‖Δ d‖ ≤ mass := by
        let p' (v : Fin n) := lastModeUVTranslateInput d.val (p v)
        let hi' v := lastModeUVTranslateInput_injOn T d (p v) (hi v)
        obtain ⟨_, h⟩ := lastMode_movingVacuum_centeredSource_le_of_injectiveSources
          T E A ρ hρ hA hE p' hi'
        have hq v : (p' v).project T (hi' v) = q v := lastModeUVTranslateInput_project T d (p v) (hi v)
        simpa only [Δ, lastModeUVCommonPeriodSource_eq_translate, mass, cost, atSource, hq] using h
      obtain ⟨U, hU, hzero⟩ := lastModeUVCommonPeriodSource_finiteSupport T p E hi
      have htsum : (∑' d, Δ d) = ∑ d ∈ U, Δ d :=
        tsum_eq_sum (fun d hd => sub_eq_zero.mpr (hzero A d hd))
      have hfold : ‖transported‖ ≤ ((n : ℝ) * E.card) * mass := by
        rw [show transported = ∑' d, Δ d from ite_eq_left he, htsum]
        calc
          _ ≤ ∑ d ∈ U, ‖Δ d‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ U, mass := Finset.sum_le_sum fun d _ => hΔ d
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hmass
      refine (norm_sub_le _ _).trans ((add_le_add hsource hfold).trans ?_)
      nlinarith
    · rw [show transported = 0 from ite_eq_right he, sub_zero]
      refine hsource.trans (le_mul_of_one_le_left hmass ?_)
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
        (Nat.cast_nonneg E.card : 0 ≤ (E.card : ℝ))]
  · intro V hp hVsrc hV he
    rw [show transported = ∑' d, Δ d from ite_eq_left he]
    exact (lastModeUVCommonPeriodSource_tsum_eq_of_jointChart T p E A V hp hVsrc hV).symm

end TiltedIsing.Impl.Transfer
