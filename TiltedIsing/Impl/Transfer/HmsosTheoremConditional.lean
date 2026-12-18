-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferNode
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
import TiltedIsing.Impl.Transfer.PhysicalHmsosFrozenLaw
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitNode
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowRealization
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.LinearAlgebra.Determinant

/-! # From the physical HMSOS limit to the theorem form

§1 [`sec:intro`]. The finite-volume marginal is the sealed
Gibbs law. At the limit one must change from reference rooting to
physical self-rooting, both for the local law and for the test fields.
-/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open TiltedIsing.Impl.Lozenge

/-- The atom normalization of the self-rooted law equals the normalization
in the frozen Gibbs law, at positive inverse temperature. -/
theorem hmsosPhysicalRootedHeightMeasure_eq_hmsosLaw
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    hmsosPhysicalRootedHeightMeasure β n Θ₁ Θ₂ = TiltedIsing.hmsosLaw β n Θ₁ Θ₂ := by
  rw [← physicalHmsosLaw_eq_hmsosLaw]
  unfold hmsosPhysicalRootedHeightMeasure physicalHmsosLaw TiltedIsing.gibbsLaw
  unfold physicalHmsosAtomPartition physicalHmsosAtomWeight
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
    (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2]
  rfl

/-- The window-limit predicate yields the frozen cylinder convergence for
every admissible positive-natural winding sequence. -/
theorem hmsosPhysicalRootedLocalLimit_convergesLocally
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (Θ : ℕ+ → ℕ+ × ℕ+)
    (hΘ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ)
    (ν : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hν : HmsosPhysicalRootedLocalLimit β θ₁ θ₂ ν) :
    TiltedIsing.ConvergesLocally (fun n ↦ TiltedIsing.hmsosLaw β n (Θ n).1 (Θ n).2) ν := by
  classical
  have hs : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by exact Nat.succ_le_succ h)
      (fun a => ⟨(a : ℕ), by exact Nat.le_succ _⟩)
  have hw : HmsosWindingsConverge Nat.succPNat
      (fun k => (Θ (Nat.succPNat k)).1) (fun k => (Θ (Nat.succPNat k)).2) θ₁ θ₂ :=
    ⟨tendsto_PNat_val_atTop_atTop.comp hs, hΘ.1.comp hs, hΘ.2.comp hs⟩
  intro A η
  let r : (ℤ × ℤ → ℤ) → ({z : ℤ × ℤ // z ∈ A} → ℤ) := A.restrict
  have hr : Measurable r := by unfold r; fun_prop
  have heq : r ⁻¹' {r η} = {h | ∀ x ∈ A, h x = η x} := by
    ext h
    change r h = r η ↔ _
    exact ⟨fun he x hx => congrFun he ⟨x, hx⟩, fun he => funext fun x => he x x.2⟩
  have hclopen : IsClopen ({r η} : Set ({z : ℤ × ℤ // z ∈ A} → ℤ)) :=
    isClopen_discrete _
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hν hβ Nat.succPNat _ _ hw A) (E := {r η}) (by rw [hclopen.frontier_eq, measure_empty])
  have hmap (p : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
      (p.map r : Measure _) {r η} = (p : Measure (ℤ × ℤ → ℤ)) {h | ∀ x ∈ A, h x = η x} := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hr hclopen.1.measurableSet, heq]
  change Tendsto (fun k => (((hmsosPhysicalCommonRootLaw β hβ (Nat.succPNat k)
    (Θ (Nat.succPNat k)).1 (Θ (Nat.succPNat k)).2).map hmsosPhysicalRootedHeight).map r :
      Measure _) {r η}) atTop (𝓝 ((ν.map r : Measure _) {r η})) at ht
  simp only [hmap] at ht
  have hindex : Tendsto (fun n : ℕ+ => (n : ℕ) - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h 1)
      (fun a => ⟨Nat.succPNat a, by simp⟩)
  refine (ht.comp hindex).congr (fun n => ?_)
  have hn : Nat.succPNat ((n : ℕ) - 1) = n := by
    apply Subtype.ext
    exact Nat.sub_add_cancel n.property
  rw [Function.comp_apply, hn]
  change (((hmsosPhysicalCommonRootLaw β hβ n (Θ n).1 (Θ n).2).map
    hmsosPhysicalRootedHeight : ProbabilityMeasure (HexCoord → ℤ)) :
      Measure (HexCoord → ℤ)) _ = _
  rw [ProbabilityMeasure.toMeasure_map]
  change ((hmsosPhysicalCommonRootMeasure β n (Θ n).1 (Θ n).2).map
    hmsosPhysicalRootedHeight) _ = _
  rw [hmsosPhysicalCommonRootMeasure_rootedHeight, hmsosPhysicalRootedHeightMeasure_eq_hmsosLaw β hβ]

private theorem integrable_rooted_eval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → HexCoord → ℤ) (shift : HexCoord → Ω → Ω)
    (hstat : ∀ v, MeasurePreserving (shift v) μ μ)
    (hshift : ∀ v w p, H (shift v p) w - H (shift v p) 0 = H p (w + v) - H p v)
    (hgrad : ∀ i : Fin 2, Integrable
      (fun p => ((H p (physicalSlopeBaseStep i) - H p 0 : ℤ) : ℝ)) μ) :
    ∀ z, Integrable (fun p => ((H p z - H p 0 : ℤ) : ℝ)) μ := by
  let R (p : Ω) (z : HexCoord) : ℝ := (H p z - H p 0 : ℤ)
  let I := {z : HexCoord | Integrable (fun p => R p z) μ}
  have hzero : (0 : HexCoord) ∈ I := by simp [I, R]
  have hadd {v w : HexCoord} (hv : v ∈ I) (hw : w ∈ I) : v + w ∈ I := by
    have ht := (hstat v).integrable_comp_of_integrable (show Integrable (fun p => R p w) μ from hw)
    have he (p : Ω) : R p (v + w) = R p v + R (shift v p) w := by
      unfold R
      rw [hshift, add_comm w v]
      push_cast
      ring
    change Integrable (fun p => R p (v + w)) μ
    have hsum : Integrable (fun p => R p v + R (shift v p) w) μ :=
      (show Integrable (fun p => R p v) μ from hv).add ht
    exact hsum.congr (Filter.Eventually.of_forall (fun p => (he p).symm))
  have hneg {v : HexCoord} (hv : v ∈ I) : -v ∈ I := by
    have ht := (hstat (-v)).integrable_comp_of_integrable (show Integrable (fun p => R p v) μ from hv)
    have he (p : Ω) : R p (-v) = -R (shift (-v) p) v := by
      unfold R
      rw [hshift, add_neg_cancel]
      push_cast
      ring
    change Integrable (fun p => R p (-v)) μ
    have hminus : Integrable (fun p => -R (shift (-v) p) v) μ := ht.neg
    exact hminus.congr (Filter.Eventually.of_forall (fun p => (he p).symm))
  let G : AddSubgroup HexCoord :=
    { carrier := I, add_mem' := hadd, zero_mem' := hzero, neg_mem' := hneg }
  have h1 : (1, 0) ∈ G := by
    simpa [G, I, R, physicalSlopeBaseStep] using hgrad 0
  have h2 : (0, 1) ∈ G := by
    simpa [G, I, R, physicalSlopeBaseStep] using hgrad 1
  intro z
  have hz := G.add_mem (G.zsmul_mem h1 z.1) (G.zsmul_mem h2 z.2)
  have he : z.1 • ((1, 0) : HexCoord) + z.2 • ((0, 1) : HexCoord) = z := by
    ext <;> simp
  rw [he] at hz
  exact hz

/-- Stationarity under common rerooting propagates integrable positive
unit gradients to every physical self-rooted evaluation. -/
theorem hmsosPhysicalRootedHeight_integrable
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hstat : ∀ v, MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure _) μ)
    (hgrad : ∀ i : Fin 2, Integrable
      (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
        ((p.2 (physicalSlopeBaseStep i) - p.2 0 : ℤ) : ℝ)) (μ : Measure _)) :
    ∀ z, Integrable (fun p => (hmsosPhysicalRootedHeight p z : ℝ)) (μ : Measure _) := by
  simpa only [hmsosPhysicalRootedHeight] using
    integrable_rooted_eval (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))
      Prod.snd hmsosPhysicalPairShift hstat
      (fun v w p => by simp [hmsosPhysicalPairShift]) hgrad

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The half-open lattice cell used by the frozen physical test pairing. -/
@[expose] def hmsosTestCell (k : ℕ+) (x : ℤ × ℤ) : Set Plane :=
  {u | (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
    u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
    (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
    u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}

private theorem testCell_measurable (k : ℕ+) (x : ℤ × ℤ) :
    MeasurableSet (hmsosTestCell k x) := by
  have h (z : ℤ) (i : Fin 2) :
      MeasurableSet ((fun u : Plane => u i) ⁻¹'
        Set.Ico ((z : ℝ) / ((k : ℕ) : ℝ)) (((z : ℝ) + 1) / ((k : ℕ) : ℝ))) :=
    measurableSet_Ico.preimage (by fun_prop)
  convert (h x.1 0).inter (h x.2 1) using 1
  ext u
  simp only [hmsosTestCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_assoc]

private theorem mem_testCell (k : ℕ+) (x : ℤ × ℤ) (u : Plane) :
    u ∈ hmsosTestCell k x ↔ x = (⌊u 0 * ((k : ℕ) : ℝ)⌋, ⌊u 1 * ((k : ℕ) : ℝ)⌋) := by
  have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.property
  rcases x with ⟨a,b⟩
  simp only [hmsosTestCell, Set.mem_ofPred_eq, div_le_iff₀ hk, lt_div_iff₀ hk, Prod.mk.injEq]
  rw [eq_comm (a := a), eq_comm (a := b), Int.floor_eq_iff, Int.floor_eq_iff]
  tauto

/-- All tests supported in one compact set use the same finite
collection of lattice cells at a fixed scale. -/
theorem hmsosTestCell_support (k : ℕ+) (K : Set Plane) (hK : IsCompact K) :
    ∃ F : Finset (ℤ × ℤ), ∀ f : Plane → ℝ, Function.support f ⊆ K →
      ∀ x ∉ F, ∫ u in hmsosTestCell k x, f u = 0 := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (((k : ℕ) : ℝ) * max 0 R + 1)
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let F := J ×ˢ J
  have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.property
  have hfloor (u : Plane) (hu : u ∈ K) (i : Fin 2) :
      ⌊u i * ((k : ℕ) : ℝ)⌋ ∈ J := by
    have hi : |u i| ≤ max 0 R :=
      by
        have hnorm := (PiLp.norm_apply_le u i).trans ((hR u hu).trans (le_max_right 0 R))
        simpa only [Real.norm_eq_abs] using hnorm
    have hup := mul_le_mul_of_nonneg_right (abs_le.mp hi).2 hk.le
    have hlo := mul_le_mul_of_nonneg_right (abs_le.mp hi).1 hk.le
    have hl := Int.lt_floor_add_one (u i * ((k : ℕ) : ℝ))
    have hh := Int.floor_le (u i * ((k : ℕ) : ℝ))
    apply Finset.mem_Icc.mpr
    constructor
    · have h : -(N : ℝ) ≤ (⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ) := by linarith
      exact_mod_cast h
    · have h : (⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h
  refine ⟨F, fun f hsub x hx => ?_⟩
  refine (setIntegral_congr_fun (testCell_measurable k x) (g := fun _ => 0) ?_).trans
    (by simp)
  intro u hu
  by_contra hfu
  have hs : u ∈ K := hsub hfu
  apply hx
  rw [(mem_testCell k x u).mp hu]
  exact Finset.mem_product.mpr ⟨hfloor u hs 0, hfloor u hs 1⟩

/-- The finite sum of cell integrals of an integrable compactly
supported test equals its integral over the plane. -/
theorem hmsosTestCell_weights (k : ℕ+) (f : Plane → ℝ)
    (hf : Integrable f volume) (hc : HasCompactSupport f) :
    ∃ F : Finset (ℤ × ℤ),
      (∀ x ∉ F, ∫ u in hmsosTestCell k x, f u = 0) ∧
      (∑ x ∈ F, ∫ u in hmsosTestCell k x, f u) = ∫ u, f u := by
  obtain ⟨F, hF⟩ := hmsosTestCell_support k (tsupport f) hc.isCompact
  have hout := hF f subset_closure
  refine ⟨F, hout, ?_⟩
  have hcover : (⋃ x : ℤ × ℤ, hmsosTestCell k x) = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, mem_testCell]
    exact ⟨_, rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint (hmsosTestCell k)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro u hx hy
    exact hxy (((mem_testCell k x u).mp hx).trans ((mem_testCell k y u).mp hy).symm)
  have hint := integral_iUnion (testCell_measurable k) hdis (μ := volume)
    (by rw [hcover]; exact hf.integrableOn)
  rw [hcover, setIntegral_univ, tsum_eq_sum hout] at hint
  exact hint.symm

/-- Changing the common root by the physical height at zero leaves the
centered tests of integral zero unchanged, sample by sample. -/
theorem hmsosTestPairing_selfRoot
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hint : ∀ z, Integrable
      (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => (p.2 z : ℝ)) (μ : Measure _))
    (k : ℕ+) (f : Plane → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (hf0 : ∫ u, f u = 0)
    (p : (HexCoord → ℤ) × (HexCoord → ℤ)) :
    TiltedIsing.testPairing (μ.map hmsosPhysicalRootedHeight : Measure _) k f
        (hmsosPhysicalRootedHeight p) =
      TiltedIsing.testPairing (μ.map Prod.snd : Measure _) k f p.2 := by
  obtain ⟨F, hzero, hsum⟩ := hmsosTestCell_weights k f (hf.integrable_of_hasCompactSupport hc) hc
  have hmeas (x : HexCoord) : Measurable (fun q : HexCoord → ℤ => (q x : ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply x)
  let a (x : HexCoord) := (p.2 x : ℝ) - ∫ q : (HexCoord → ℤ) × (HexCoord → ℤ), (q.2 x : ℝ) ∂(μ : Measure _)
  let c := (p.2 0 : ℝ) - ∫ q : (HexCoord → ℤ) × (HexCoord → ℤ), (q.2 0 : ℝ) ∂(μ : Measure _)
  have he (x : HexCoord) :
      (hmsosPhysicalRootedHeight p x : ℝ) -
          (∫ q : HexCoord → ℤ, (q x : ℝ) ∂(μ.map hmsosPhysicalRootedHeight : Measure _)) = a x - c := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable (hmeas x).aestronglyMeasurable]
    simp only [hmsosPhysicalRootedHeight, Int.cast_sub, integral_sub (hint x) (hint 0)]
    dsimp [a, c]
    ring
  have he' (x : HexCoord) :
      (p.2 x : ℝ) - (∫ q : HexCoord → ℤ, (q x : ℝ) ∂(μ.map Prod.snd : Measure _)) = a x := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      measurable_snd.aemeasurable (hmeas x).aestronglyMeasurable]
  change (∑' x, _ * ∫ u in hmsosTestCell k x, f u) = ∑' x, _ * ∫ u in hmsosTestCell k x, f u
  simp_rw [he, he', sub_mul]
  rw [tsum_eq_sum (s := F), tsum_eq_sum (s := F), Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, hf0, mul_zero, sub_zero]
  all_goals intro x hx; simp [hzero x hx]

/-- The frozen Gaussian test limit is invariant under physical
self-rooting of the common-root limiting coupling. -/
theorem hmsosHasGFFScalingLimit_selfRoot
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hint : ∀ z, Integrable
      (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => (p.2 z : ℝ)) (μ : Measure _))
    (s : ℝ) (L : Plane ≃ₗ[ℝ] Plane)
    (hgff : TiltedIsing.HasGFFScalingLimit (μ.map Prod.snd) s L) :
    TiltedIsing.HasGFFScalingLimit (μ.map hmsosPhysicalRootedHeight) s L := by
  intro m f hf
  obtain ⟨hpos, ht⟩ := hgff m f hf
  let X (ν : ProbabilityMeasure (HexCoord → ℤ)) (k : ℕ+) (h : HexCoord → ℤ) :
      EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j => TiltedIsing.testPairing ν k (f j) h)
  have hm (ν : ProbabilityMeasure (HexCoord → ℤ)) (k : ℕ+) : Measurable (X ν k) := by
    apply Measurable.comp (by fun_prop : Measurable (WithLp.toLp 2))
    apply Measurable.of_eval
    intro j
    obtain ⟨F, hzero, _⟩ := hmsosTestCell_weights k (f j)
      ((hf j).1.continuous.integrable_of_hasCompactSupport (hf j).2.1) (hf j).2.1
    change Measurable (fun h : HexCoord → ℤ =>
      ∑' x, ((h x : ℝ) - ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(ν : Measure _)) * ∫ u in hmsosTestCell k x, f j u)
    have hfin (h : HexCoord → ℤ) :
        (∑' x, ((h x : ℝ) - ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(ν : Measure _)) *
          ∫ u in hmsosTestCell k x, f j u) =
        ∑ x ∈ F, ((h x : ℝ) - ∫ g : HexCoord → ℤ, (g x : ℝ) ∂(ν : Measure _)) *
          ∫ u in hmsosTestCell k x, f j u :=
      tsum_eq_sum (fun x hx => by rw [hzero x hx, mul_zero])
    simp_rw [hfin]
    exact Finset.measurable_sum _ (fun x _ =>
      (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_pi_apply x)).sub_const _).mul_const _)
  refine ⟨hpos, ⟨fun k => (hm _ k).aemeasurable, ht.aemeasurable_limit, ?_⟩⟩
  apply ht.tendsto.congr'
  filter_upwards with k
  apply Subtype.ext
  change ((μ.map Prod.snd : Measure _) ).map (X _ k) =
    ((μ.map hmsosPhysicalRootedHeight : Measure _)).map (X _ k)
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (hm _ _) measurable_snd,
    Measure.map_map (hm _ _) hmsosPhysicalRootedHeight_continuous.measurable]
  apply congrArg ((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map)
  funext p
  apply WithLp.ofLp_injective 2
  funext j
  exact (hmsosTestPairing_selfRoot μ hint k (f j) (hf j).1.continuous (hf j).2.1
    (hf j).2.2 p).symm

/-- Translation of the physical height followed by self-rooting. -/
@[expose] def hmsosSelfRootShift (v : HexCoord) (h : HexCoord → ℤ) : HexCoord → ℤ :=
  fun x => h (x + v) - h v

/-- The theorem-form input at the physical source node, Theorem 6.1 [`thm:hmsos-gff-complete`].
The GFF parameters here are the diagonal covariance witnesses for the
actual HMSOS reference law, in the physical coordinates. -/
@[expose] def HmsosGffCompleteStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (HexCoord → ℤ),
        HmsosPhysicalRootedLocalLimit β θ₁ θ₂ μ ∧
        (∀ ν : ProbabilityMeasure (HexCoord → ℤ),
          HmsosPhysicalRootedLocalLimit β θ₁ θ₂ ν → ν = μ) ∧
        (∀ᵐ h ∂(μ : Measure (HexCoord → ℤ)), h 0 = 0) ∧
        (∀ v, MeasurePreserving (hmsosSelfRootShift v) (μ : Measure (HexCoord → ℤ)) μ) ∧
        (∀ E : Set (HexCoord → ℤ), MeasurableSet E →
          (∀ v, hmsosSelfRootShift v ⁻¹' E = E) →
            (μ : Measure (HexCoord → ℤ)) E = 0 ∨ (μ : Measure (HexCoord → ℤ)) Eᶜ = 0) ∧
        (∀ i : Fin 2,
          Integrable (fun h : HexCoord → ℤ => (h (physicalSlopeBaseStep i) : ℝ))
            (μ : Measure (HexCoord → ℤ)) ∧
          (∫ h : HexCoord → ℤ, (h (physicalSlopeBaseStep i) : ℝ) ∂(μ : Measure (HexCoord → ℤ))) =
            -(if i = 0 then θ₁ else θ₂)) ∧
        ∃ (R : StationaryErgodicLozengeLaw) (aStar : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane),
          HmsosDiagonalReferenceLimit β θ₁ θ₂ R ∧
          (∀ i, lozengeOrientationDensity R i = physicalFaceDensities θ₁ θ₂ i) ∧
          HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw R) aStar AD Ld ∧
          HmsosHasLocalSobolevGffLimit μ
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity R 2)
            ((hmsosPhysicalCoordinateEquiv R).symm.trans Ld) 2

private theorem hmsosPhysicalAmplitude_pos (R : StationaryErgodicLozengeLaw)
    (aStar : ℝ) (ha : 0 < aStar) (AD : Plane ≃ₗ[ℝ] Plane)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ : lozengeOrientationDensity R 2 = physicalFaceDensities θ₁ θ₂ 2) :
    0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity R 2 := by
  have hd : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hρpos : 0 < lozengeOrientationDensity R 2 := by
    rw [hρ]
    exact (physical_coordinate_matrix θ₁ θ₂ hθ₁ hθ₂).2
  exact div_pos (Real.sqrt_pos_of_pos (div_pos ha (abs_pos.mpr hd))) hρpos

/-- The theorem-form bridge from the completed physical source statement
to the verbatim frozen HMSOS conclusion (Theorem 1 [`thm:gff-limits`]). -/
theorem hmsos_gff_limits_of_statements (hcomplete : HmsosGffCompleteStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L := by
  obtain ⟨β₀, _, hβs⟩ := hcomplete θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, fun β hβ hβ₀ => ?_⟩
  obtain ⟨μ, hlocal, _, hroot, hstat, _, hgrad, R, aStar, AD, Ld, _, hρ, hp, hgff⟩ := hβs β hβ₀
  refine ⟨μ, hmsosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ μ hlocal, ?_,
    _, hmsosPhysicalAmplitude_pos R aStar hp.1 AD θ₁ θ₂ hθ₁ hθ₂ (hρ 2), _, hgff.1⟩
  have hstep (i : Fin 2) : Integrable
      (fun h : HexCoord → ℤ => ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ))
      (μ : Measure (HexCoord → ℤ)) := by
    apply (hgrad i).1.congr
    filter_upwards [hroot] with h h0
    simp [h0]
  intro z
  apply (integrable_rooted_eval (μ : Measure (HexCoord → ℤ)) id hmsosSelfRootShift hstat
    (fun v w h => by simp [hmsosSelfRootShift]) hstep z).congr
  filter_upwards [hroot] with h h0
  simp [h0]

/-- Assemble the frozen conclusion directly from the compiled physical
transfer and local-limit helpers, using the internal whole-mark window
realization theorem. -/
theorem hmsos_gff_limits_of_transfer_statements
    (hjoint : HmsosJointDiagonalLimitStatement)
    (hmoments : HmsosJointExponentialLimitingMomentsStatement)
    (hdiagonal : HmsosDiagonalGffStatement)
    (hcovariance : HmsosHeightCovarianceLimitStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L := by
  obtain ⟨βt, _, ht⟩ := hmsosGffPhysicalTransfer_of_source_statements
    hjoint hmsosJointWindowRealization_node hmoments hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βl, C, c, c', Cp, _, _, _, _, _, hl⟩ := hmsosPhysicalLocalLimit_of_source_statements
    hjoint hmsosJointWindowRealization_node hmoments hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βv, hv⟩ := hcovariance θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max (max βt βl) βv, ?_⟩
  intro β hβ hβs
  have hβtl := (le_max_left (max βt βl) βv).trans hβs
  obtain ⟨R, μ, hlocal, hR, hρ, aStar, AD, Ld, hp, hgff⟩ :=
    ht β ((le_max_left _ _).trans hβtl)
  obtain ⟨ν, hν, _⟩ := hl β ((le_max_right _ _).trans hβtl)
  have he := hmsosPhysicalJointLocalLimit_unique β θ₁ θ₂ hβ hθ₁ hθ₂ ν μ hν.localLimit hlocal
  subst ν
  have hrooted := hmsosPhysicalRootedHeight_integrable μ hν.stationary
    (fun i => (hν.mean_slopes i).2.1)
  have hdisp : Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      (hmsosTransferDisplacement p 0 : ℝ)) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := by
    have hi : Integrable (fun z : ℤ => (z : ℝ))
        (hmsosPhysicalCouplingDisplacementLaw μ : Measure ℤ) := by
      apply (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).mp
      simpa only [Real.rpow_one, Real.norm_eq_abs] using
        (hν.displacement_bounds.2 1 (by norm_num)).1
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hmsosPhysicalPairDisplacement_continuous.measurable.aemeasurable).mp hi
  have h0 : Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => (p.2 0 : ℝ))
      (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := by
    apply hdisp.congr
    filter_upwards [hν.reference_root] with p h
    simp [hmsosTransferDisplacement, h]
  have hcommon (z : HexCoord) :
      Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => (p.2 z : ℝ))
        (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := by
    have hi : Integrable (fun p => (hmsosPhysicalRootedHeight p z : ℝ) + (p.2 0 : ℝ))
        (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) := (hrooted z).add h0
    simpa [hmsosPhysicalRootedHeight] using hi
  refine ⟨μ.map hmsosPhysicalRootedHeight,
    hmsosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ _ hν.rooted_marginal,
    ?_,
    Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) / lozengeOrientationDensity R 2,
    hmsosPhysicalAmplitude_pos R aStar hp.1 AD θ₁ θ₂ hθ₁ hθ₂ (hρ 2), (hmsosPhysicalCoordinateEquiv R).symm.trans Ld, ?_⟩
  · intro z
    rw [ProbabilityMeasure.toMeasure_map]
    have hm : Measurable (fun h : HexCoord → ℤ => (h z : ℝ)) :=
      (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (measurable_pi_apply z)
    exact (integrable_map_measure hm.aestronglyMeasurable
      hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mpr (hrooted z)
  · obtain ⟨aCov, ACov, LCov, haCov, _, hCov⟩ :=
      hv β hβ ((le_max_right _ _).trans hβs) R hR
    exact hmsosHasGFFScalingLimit_selfRoot μ hcommon _ _
      (hgff (logarithmicHeightVarianceInput_of_heightCovarianceLimit R aCov ACov LCov haCov hCov)).2

end TiltedIsing.Impl.Transfer
end
