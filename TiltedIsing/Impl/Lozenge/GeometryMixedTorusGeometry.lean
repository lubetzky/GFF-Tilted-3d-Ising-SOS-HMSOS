-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicClasses
public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicEntropy
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness
public import TiltedIsing.Impl.Lozenge.GeometryMixedFatGeometry
public import TiltedIsing.Impl.RG.MixedSummandSplit

/-! # Periodic fat mixed patterns without a radius-to-systole premise

The geometric and entropy assertions in the proof of Proposition 3.12 [`prop:mixed-envelopes`] use the
actual quotient footprints. Activities can be arbitrary nonnegative
weights, since only the existence of a contributing summand is used.
The separate numerical estimates must use the physical HMSOS activities.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section
attribute [local instance] Classical.propDecidable
local instance mixedTorusGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance mixedTorusGeometryVertexEq (L : AddSubgroup HexCoord) : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The rooted source family of actual periodic fat coefficient
patterns; tilings, activities and decompositions are not counted as labels. -/
def rootedPeriodicMixedFatPatterns (β : ℝ) (hR : 2 ≤ historyRadius β)
    (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {Q | root ∈ TorusPatterns.lozengePatternSupport Q ∧
    ∃ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      P.card = s ∧ periodicTilePattern n Θ₁ Θ₂ P = Q ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected ∧
      periodicMixedFatCoefficient φ z (historyBudget β) (historyLength β)
        (historyRadius β) (historyThinThreshold β) hR P ≠ 0}

/-- The common torus geometric error. -/
def mixedTorusGeometryError (C β : ℝ) : ℝ :=
  70 / historyRadius β + 32 * (historyThinThreshold β + C * historyLength β / historyBudget β)

/-- The torus geometric error has the same vanishing scale as in the plane. -/
theorem mixedTorusGeometryError_tendsto (C : ℝ) :
    Tendsto (mixedTorusGeometryError C) atTop (𝓝 0) := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi : Tendsto (fun β => 22 / historyRadius β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hR).const_mul 22
  convert (mixedFatGeometryError_tendsto C).add hi using 1
  · funext β
    dsimp [mixedTorusGeometryError,mixedFatGeometryError]
    ring
  · simp

/-- The fat geometric and entropy clauses of the torus extension,
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Elementary lozenges are embedded, as in the periodic
setting; the history radius is unrestricted. This helper does not
assert the separate numerical bounds on physical activities. -/
theorem mixedEnvelopes_torusGeometryEntropy :
    ∃ (D : ℝ) (ε : ℝ → ℝ), 0 < D ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      ∀ n Θ₁ Θ₂ : ℕ+, 2 < flatTorusSystole n Θ₁ Θ₂ →
      (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        periodicMixedFatCoefficient φ z (historyBudget β) (historyLength β)
          (historyRadius β) (historyThinThreshold β) hR P ≠ 0 →
        historyBudget β ≤ P.card ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
          ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
      ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
        ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((ε β + D / flatTorusSystole n Θ₁ Θ₂) * s) := by
  obtain ⟨C,hC,hgeom⟩ := periodicMixedSixClass_of_systole
  obtain ⟨D,hD,hcount⟩ := mixedPeriodicSixUnions_entropy C hC
  let ε := fun β => |mixedRootedEntropyRate C D β| + |mixedTorusGeometryError C β| + Real.exp (-β)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,abs_zero,add_zero] using
      (((mixedRootedEntropyRate_tendsto C D).abs).add
        (mixedTorusGeometryError_tendsto C).abs).add Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨2 * D,ε,by linarith,hεlim,?_⟩
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [historyScales C hC,hcount,eventually_gt_atTop (0 : ℝ),
    hd.eventually (eventually_lt_nhds zero_lt_one)] with β hsc hcount hβ hd
  have hR := hsc.2.2.2.2.2.1
  have hε : 0 < ε β := by dsimp [ε]; positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  refine ⟨hR,hε,hr,?_⟩
  intro n Θ₁ Θ₂ hsys
  have hfat (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
      (hc : periodicMixedFatCoefficient φ z (historyBudget β) (historyLength β)
        (historyRadius β) (historyThinThreshold β) hR P ≠ 0) :
      historyBudget β ≤ P.card ∧ ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
      ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
        (historyThinThreshold β + C * historyLength β / historyBudget β)
        (C * historyRadius β ^ 2 / historyLength β) P.card root,
        p.tiles = periodicTilePattern n Θ₁ Θ₂ P := by
    obtain ⟨F,hF,hgood⟩ := periodicMixedFatCoefficient_exists_summand hc
    have hPne : P.Nonempty := by
      obtain ⟨v⟩ := hconn.nonempty
      obtain ⟨q,hq,_⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ P v.val).mp v.property
      exact ⟨q,hq⟩
    have hsize := periodicMixedFat_size φ (fun D : F => D.val)
      (fun D => (hF.1 D.val D.property).1) _ _ _ _ hR
      (by unfold historyBudget; positivity) hd P hPne hF.union_eq hgood
    exact ⟨hsize,(hgeom n Θ₁ Θ₂ φ _ _ _ _ hR hsc.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2 hsys
      F (fun D => D.val) (fun D => hF.1 D.val D.property) hF.pairwise_disjoint
      P hF.union_eq hconn hgood.le).2⟩
  constructor
  · intro φ z P hconn hc
    obtain ⟨hsize,hp⟩ := hfat φ z P hconn hc
    obtain ⟨root⟩ := hconn.nonempty
    obtain ⟨p,hp⟩ := hp root.val root.property
    have hδ : 0 ≤ historyThinThreshold β + C * historyLength β / historyBudget β := by
      unfold historyThinThreshold historyLength historyBudget
      positivity
    have hh := p.isFatTorus hR hδ
    rw [hp] at hh
    refine ⟨hsize,hh.mono_error ?_⟩
    change mixedTorusGeometryError C β ≤ ε β
    dsimp [ε]
    linarith [le_abs_self (mixedTorusGeometryError C β),abs_nonneg (mixedRootedEntropyRate C D β),
      Real.exp_pos (-β)]
  · intro root s
    by_cases hs : historyBudget β ≤ (s : ℝ)
    · obtain ⟨hf,hb⟩ := hcount n Θ₁ Θ₂ s root hsys.le (by rwa [← mixedHistoryBudget_eq])
      let f : (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s) →
          periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
            (witnessKappa C β) s root := fun Q => ⟨Q.val,by
        obtain ⟨hroot,φ,z,P,hsize,hPQ,hconn,hc⟩ := Q.property
        have hrootP : root ∈ periodicPatternSupport n Θ₁ Θ₂ P := by
          rw [← hPQ,periodicTilePattern_support] at hroot
          exact hroot
        obtain ⟨p,hp⟩ := (hfat φ z P hconn hc).2 root hrootP
        have hh : ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
            (historyThinThreshold β + C * historyLength β / historyBudget β)
            (C * historyRadius β ^ 2 / historyLength β) P.card root,
            p.tiles = Q.val := ⟨p,hp.trans hPQ⟩
        rw [hsize,mixedHistoryBudget_eq β] at hh
        exact hh⟩
      have hi : Function.Injective f := by
        intro Q V he
        apply Subtype.ext
        exact congrArg (fun q : periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
          (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
          (witnessKappa C β) s root => q.val) he
      letI := hf
      letI : Finite (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s) := Finite.of_injective f hi
      refine ⟨Set.toFinite _,?_⟩
      have hc : ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
            (witnessKappa C β) s root) := by exact_mod_cast Nat.card_le_card_of_injective f hi
      apply (hc.trans hb).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [ε]
      linarith [le_abs_self (mixedRootedEntropyRate C D β),abs_nonneg (mixedTorusGeometryError C β),
        Real.exp_pos (-β)]
    · have he : rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro Q ⟨_,φ,z,P,hsize,_,hconn,hc⟩
        exact hs (by simpa only [hsize] using (hfat φ z P hconn hc).1)
      rw [he]
      exact ⟨Set.finite_empty,by simp [Real.exp_nonneg]⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## Geometric portion of `prop:mixed-envelopes#torus-clause`

```lean
theorem mixedEnvelopes_torusGeometryEntropy :
    ∃ (D : ℝ) (ε : ℝ → ℝ), 0 < D ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      ∀ n Θ₁ Θ₂ : ℕ+, 2 < flatTorusSystole n Θ₁ Θ₂ →
      (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        periodicMixedFatCoefficient φ z (historyBudget β) (historyLength β)
          (historyRadius β) (historyThinThreshold β) hR P ≠ 0 →
        historyBudget β ≤ P.card ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
          ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
      ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
        ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((ε β + D / flatTorusSystole n Θ₁ Θ₂) * s)
```

* The rate ε is β-only and tends to zero; D is absolute and precedes every temperature and torus.
* The elementary-lozenge regime is `2 < flatTorusSystole ...`; no inequality comparing Rβ with the systole is assumed.
* Each connected pattern with a nonzero fat coefficient has minimum size Bβ and is (εβ,Rβ/2)-fat.
* The coefficient uses the actual quotient footprints and all compatible defect decompositions; arbitrary nonnegative activities are permitted for these geometric implications.
* The family `rootedPeriodicMixedFatPatterns` counts actual unordered lozenge sets with all references, weights and decompositions existential, without duplicate labels.
* The count is finite and at most exp((εβ + D/systole) s), uniformly including noncontractible patterns.
* The separate numerical bounds for physical periodic HMSOS activities are not part of this helper; the full torus node remains unclaimed.
-/
