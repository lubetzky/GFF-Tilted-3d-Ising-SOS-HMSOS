-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedProbability
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityGoodCase

/-! # The good-component part of the quenched displacement tail

Rooted connected supports are counted on the
quotient, including wrapping supports; their full marks have already
been summed into the support activity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) :=
  Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : Finite (TransverseTorus n Θ₁ Θ₂) :=
  transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)

/-- A good connected support has the source exponential activity bound,
uniformly over the reference and the quotient. -/
theorem hmsosGoodSupport_activity_bound :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      PeriodicSupportConnected D → ¬ periodicFootprintBad φ (historyBudget β) D →
      periodicHmsosDefectActivity φ β D ≤
        ENNReal.ofReal (Real.exp (-β / 2 * D.card)) := by
  obtain ⟨β₀,hprod⟩ := hmsosConditionalLocality_goodCaseActivityProduct
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ D hc hg
  let F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)) :=
    fun a => if a = 0 then {D} else ∅
  have hconn : ∀ a E, E ∈ F a → PeriodicSupportConnected E := by
    intro a E hE
    fin_cases a <;> simp [F] at hE
    subst E
    exact hc
  have hcomp : ∀ a, @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) (F a) := by
    intro a E hE J hJ hne
    fin_cases a
    · have hE' : E = D := Finset.mem_singleton.mp hE
      have hJ' : J = D := Finset.mem_singleton.mp hJ
      exact (hne (hE'.trans hJ'.symm)).elim
    · exact (Finset.notMem_empty E hE).elim
  have hsub : ∀ a E, E ∈ F a → E ⊆ D := by
    intro a E hE
    fin_cases a <;> simp [F] at hE
    subst E
    exact Finset.Subset.refl _
  have hunion : D = (F 0).biUnion id ∪ (F 1).biUnion id := by simp [F]
  have hthin : ((periodicFootprintPattern φ D).card : ℝ) < historyBudget β * D.card :=
    lt_of_not_ge hg
  have h := hprod β hβ n Θ₁ Θ₂ φ D F hconn hcomp hsub hunion hthin
  simpa [F, Fin.prod_univ_two] using h

/-- A complete-fiber atom carries a good connected component of at least
`r` squares through one of the prescribed roots. -/
def hmsosGoodRootedComponentEvent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℕ) :
    Set (HmsosPeriodicCompleteFiberState φ) :=
  {σ | ∃ D : Finset (TransverseTorus n Θ₁ Θ₂),
    PeriodicSupportConnected D ∧ r ≤ D.card ∧
    (∃ v ∈ W, v ∈ D) ∧ ¬ periodicFootprintBad φ (historyBudget β) D ∧
    σ ∈ hmsosCompleteFiberSupportEvent φ D}

/-- Deletion, the `64^m` support count, and geometric summation give the
uniform good-component probability tail on the complete physical fiber. -/
theorem hmsosCompleteFiber_goodRooted_tail :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hβ : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℕ), W.card ≤ 25 →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
        (hmsosGoodRootedComponentEvent φ β W r) ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4)) := by
  obtain ⟨βact,hact⟩ := hmsosGoodSupport_activity_bound
  obtain ⟨βtail,htail⟩ := hmsosConditionalLocality_goodCaseGeometricTail
  refine ⟨max βact βtail, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hs W r hW
  let μ := (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
  let S : ℕ → Set (Finset (TransverseTorus n Θ₁ Θ₂)) := fun m =>
    {D | hmsosGoodCaseRootedSupports W m D ∧
      ¬ periodicFootprintBad φ (historyBudget β) D}
  have hcover : hmsosGoodRootedComponentEvent φ β W r ⊆
      ⋃ k : ℕ, ⋃ D : S (r+k), hmsosCompleteFiberSupportEvent φ D.1 := by
    rintro σ ⟨D,hc,hr,hroot,hgood,hσ⟩
    refine Set.mem_iUnion.mpr ⟨D.card-r, ?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨D,⟨?_,hc,hroot⟩,hgood⟩,hσ⟩
    omega
  have hterm (k : ℕ) :
      (∑' D : S (r+k), μ (hmsosCompleteFiberSupportEvent φ D.1)) ≤
        ENNReal.ofReal (25 * (192 : ℝ)^(r+k) *
          Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
    letI : Fintype (S (r+k)) := Fintype.ofFinite _
    have hcard : Fintype.card (S (r+k)) ≤ 25 * 64^(r+k) := by
      rw [Set.fintypeCard_eq_ncard]
      have hsub : S (r+k) ⊆ hmsosGoodCaseRootedSupports W (r+k) :=
        fun D hD => hD.1
      exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (hmsosGoodCase_rootedSupportCount W (r+k))).trans
          (Nat.mul_le_mul_right _ hW)
    have hbound (D : S (r+k)) : μ (hmsosCompleteFiberSupportEvent φ D.1) ≤
        ENNReal.ofReal (Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
      have hd := hmsosCompleteFiber_support_occurrence_le φ β hs D.1 D.2.1.2.1
      have ha := hact β ((le_max_left _ _).trans hβ) n Θ₁ Θ₂ φ D.1
        D.2.1.2.1 D.2.2
      have he : D.1.card = r+k := D.2.1.1
      calc
        _ ≤ ENNReal.ofReal (Real.exp (-β/2 * D.1.card)) := hd.trans ha
        _ = _ := congrArg (fun m : ℕ => ENNReal.ofReal (Real.exp (-β/2 * m))) he
    calc
      _ ≤ ∑ _D : S (r+k),
          ENNReal.ofReal (Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun D _ => hbound D
      _ = (Fintype.card (S (r+k)) : ENNReal) *
          ENNReal.ofReal (Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by simp
      _ ≤ ENNReal.ofReal ((25 : ℝ) * 64^(r+k)) *
          ENNReal.ofReal (Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ bot_le
        exact_mod_cast hcard
      _ ≤ ENNReal.ofReal ((25 : ℝ) * 192^(r+k)) *
          ENNReal.ofReal (Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ bot_le
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hsum : μ (hmsosGoodRootedComponentEvent φ β W r) ≤
      ∑' k : ℕ, ENNReal.ofReal (25 * (192 : ℝ)^(r+k) *
        Real.exp (-β/2 * ((r+k : ℕ) : ℝ))) := by
    exact (μ.mono hcover).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun k => (measure_iUnion_le _).trans (hterm k)))
  have hgeom := htail β ((le_max_right _ _).trans hβ) (1/10) (r : ℝ) (by norm_num)
  have hceil : ⌈(r : ℝ) / (10 * (1/10))⌉₊ = r := by norm_num
  dsimp only at hgeom
  rw [hceil, show (40 : ℝ)*(1/10)=4 by norm_num] at hgeom
  exact hsum.trans hgeom

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosGoodSupport_activity_bound`

```lean
theorem hmsosGoodSupport_activity_bound :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      PeriodicSupportConnected D → ¬ periodicFootprintBad φ (historyBudget β) D →
      periodicHmsosDefectActivity φ β D ≤
        ENNReal.ofReal (Real.exp (-β / 2 * D.card))
```

### `hmsosCompleteFiber_goodRooted_tail`

```lean
theorem hmsosCompleteFiber_goodRooted_tail :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hβ : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℕ), W.card ≤ 25 →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
        (hmsosGoodRootedComponentEvent φ β W r) ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4))
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
