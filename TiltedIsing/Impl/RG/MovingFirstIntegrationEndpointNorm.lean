-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFirstStepNorm
import Mathlib.Tactic

/-! # Quantitative endpoint norm at the moving signed kernel

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The degree factor is installed in the
first-step estimate and removed from the definition of the coefficient.
The original interaction is then split into the two moving Fermi flavors.
-/

public section
open Classical Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Fermi splitting is continuous at each fixed ordered tuple when
both moving points and the underlying signed support coefficients are continuous. -/
theorem movingFirstStep_fermiCoefficient_continuous
    {Y : Type*} [TopologicalSpace Y]
    (K : Y → Finset FieldOccurrence → ℂ) (p : Y → Fin 2 → ℝ × ℝ)
    (hK : ∀ S, Continuous fun y => K y S)
    (hp : ∀ w, Continuous fun y => p y w)
    (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    Continuous fun y => initialEndpoint_fermiKernel (K y) (p y) n α x := by
  unfold initialEndpoint_fermiKernel initialEndpoint_orderedSupport infraredFermiPhase
  apply (continuous_const.mul (hK _)).mul
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply continuous_finsetSum _
  intro i _
  apply Complex.continuous_ofReal.comp
  have hd : Continuous fun q : ℝ × ℝ => sourceMomentumDot q (rgIntegerDisplacement (x i)) := by
    unfold sourceMomentumDot
    fun_prop
  apply hd.comp
  by_cases h : (α i).val % 2 = 0
  · simp only [infraredSignedMomentum, h, ite_true]
    exact hp _
  · simp only [infraredSignedMomentum, h, ite_false]
    exact (hp _).neg

/-- The actual signed moving first-step coefficients have a common
infrared endpoint norm at the prescribed scale, for every choice of
paired Fermi points. The spatial and degree reserves are explicit. -/
theorem movingFirstStepAnchoredEndpointNorm_of_quantitativeCoefficients
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) (s : {x : ℝ // 0 < x}) (hs : s.val ≤ 1)
    (h : FirstStepFamilyQuantitativeMovingCoefficients D F (4 / ε.val)) :
    ∃ (a κ : {x : ℝ // 0 < x}) (η E E₀ q : ℝ) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧ 0 < E ∧ 0 < E₀ ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ (sites : ℕ ≃ (ℤ × ℤ)),
      (∀ y (p : Fin 2 → ℝ × ℝ),
        conditionalRGInfraredEndpointNorm ε s κ
          (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D L T 1 sites y) p) ≤
          ENNReal.ofReal (E * Real.exp (-q * Real.rpow β (2/5)))) ∧
      (∀ y, anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a
          ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩ ≤
          ENNReal.ofReal (E₀ * Real.exp (-q * Real.rpow β (2/5)))) ∧
      ∀ S : Finset FieldOccurrence,
        Continuous fun y => movingFirstStepSignedKernel Q D L T 1 sites y S := by
  obtain ⟨a,ha,_,_,L,T,E,q,hE,hq,hb⟩ := h
  obtain ⟨hκ,hη,hmargin⟩ := initialEndpoint_spatialChoices a s.val ha s.property hs
  let A := 16 * (1 + 4/(a/2)^2 + 24/(a/2)^4) * (s.val^2)⁻¹
  let c : {x : ℝ // 0 < x} := ⟨4/ε.val, div_pos (by norm_num) ε.property.1⟩
  have hA : 0 < A := by dsimp [A]; positivity [s.property]
  refine ⟨⟨a,ha⟩,⟨a/8,hκ⟩,a/2,A*E,E,q,L,T,hη,hmargin,mul_pos hA hE,hE,hq,?_⟩
  filter_upwards [hb] with β hb
  intro hβ ξ hξ Q sites
  let δ := ENNReal.ofReal (E * Real.exp (-q * Real.rpow β (2/5)))
  have hw y : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) ⟨a,ha⟩ c ≤ δ := by
    apply movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L T D y sites ⟨a,ha⟩ c δ
      ENNReal.ofReal_ne_top
    intro n root
    let site := firstTreeWindowSite sites n
    have hn := (hb hβ ξ hξ Q (fun _ => 1) (by simp) n site
      (sites.injective.comp Fin.val_injective)).1 y (fun j => (firstTreeWindowOutput sites n j).1) root
    have he : (fun j => ((firstTreeWindowOutput sites n j).1, firstTreeOutputCoordinate site j)) =
        firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    rwa [he] at hn
  refine ⟨?_, hw, ?_⟩
  · intro y p
    apply (initialEndpoint_norm_le _ p ε s ⟨a/8,hκ⟩ (a/2) ⟨a,ha⟩ c
      hs hη hmargin le_rfl).trans
    apply (mul_le_mul' le_rfl (hw y)).trans_eq
    change ENNReal.ofReal A * ENNReal.ofReal (E * Real.exp (-q * Real.rpow β (2/5))) = _
    rw [← ENNReal.ofReal_mul hA.le, ← mul_assoc]
  · intro S
    apply movingFirstStepSignedKernel_continuous_of_coefficient_continuity Q D L T 1 sites _ S
    intro n site hinj U hU
    have he := (hb hβ ξ hξ Q (fun _ => 1) (by simp) n site hinj).2 U hU
    -- Every coefficient at the degree weighting is a fixed nonzero
    -- multiple of the corresponding unweighted coefficient.
    have hscale : (fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        (monomialBasis n).coord U
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c.val site i)) =
      fun y => (c.val : ℂ)^U.card * ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        (monomialBasis n).coord U
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) 1 site i) := by
      funext y
      rw [← tsum_mul_left]
      exact tsum_congr (fun i => firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate
        Q L T D y (fun _ => 1) c.val site i U)
    change Continuous (fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, _) at he
    rw [hscale] at he
    have hne : (c.val : ℂ)^U.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr c.property.ne')
    have hconst : Continuous (fun _ : ι => ((c.val : ℂ)^U.card)⁻¹) := continuous_const
    have h' := hconst.mul he
    convert h' using 1
    funext y
    change _ = ((c.val : ℂ)^U.card)⁻¹ * (((c.val : ℂ)^U.card) * _)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- The actual signed moving first-step coefficients have a common
infrared endpoint norm at the prescribed scale, for every choice of
paired Fermi points. The spatial and degree reserves are explicit. -/
theorem movingFirstStepEndpointNorm_of_quantitativeCoefficients
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) (s : {x : ℝ // 0 < x}) (hs : s.val ≤ 1)
    (h : FirstStepFamilyQuantitativeMovingCoefficients D F (4 / ε.val)) :
    ∃ (a κ : {x : ℝ // 0 < x}) (η E q : ℝ) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧ 0 < E ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ (sites : ℕ ≃ (ℤ × ℤ)),
      (∀ y (p : Fin 2 → ℝ × ℝ),
        conditionalRGInfraredEndpointNorm ε s κ
          (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D L T 1 sites y) p) ≤
          ENNReal.ofReal (E * Real.exp (-q * Real.rpow β (2/5)))) ∧
      ∀ S : Finset FieldOccurrence,
        Continuous fun y => movingFirstStepSignedKernel Q D L T 1 sites y S := by
  obtain ⟨a, κ, η, E, E₀, q, L, T, hη, hmargin, hE, hE₀, hq, hfinal⟩ :=
    movingFirstStepAnchoredEndpointNorm_of_quantitativeCoefficients D F ε s hs h
  refine ⟨a, κ, η, E, q, L, T, hη, hmargin, hE, hq, ?_⟩
  filter_upwards [hfinal] with β hβ
  intro hmem ξ hξ Q sites
  have h := hβ hmem ξ hξ Q sites
  exact ⟨h.1, h.2.2⟩

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `movingFirstStep_fermiCoefficient_continuous`

```lean
theorem movingFirstStep_fermiCoefficient_continuous
    {Y : Type*} [TopologicalSpace Y]
    (K : Y → Finset FieldOccurrence → ℂ) (p : Y → Fin 2 → ℝ × ℝ)
    (hK : ∀ S, Continuous fun y => K y S)
    (hp : ∀ w, Continuous fun y => p y w)
    (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    Continuous fun y => initialEndpoint_fermiKernel (K y) (p y) n α x
```

The nonuniform, fixed-position statements `hK` and `hp` imply continuity of one ordered phased coefficient at `α,x`.

### `movingFirstStepEndpointNorm_of_quantitativeCoefficients`

```lean
theorem movingFirstStepEndpointNorm_of_quantitativeCoefficients
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) (s : {x : ℝ // 0 < x}) (hs : s.val ≤ 1)
    (h : FirstStepFamilyQuantitativeMovingCoefficients D F (4 / ε.val)) :
    ∃ (a κ : {x : ℝ // 0 < x}) (η E q : ℝ) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧ 0 < E ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ (sites : ℕ ≃ (ℤ × ℤ)),
      (∀ y (p : Fin 2 → ℝ × ℝ),
        conditionalRGInfraredEndpointNorm ε s κ
          (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D L T 1 sites y) p) ≤
          ENNReal.ofReal (E * Real.exp (-q * Real.rpow β (2/5)))) ∧
      ∀ S : Finset FieldOccurrence,
        Continuous fun y => movingFirstStepSignedKernel Q D L T 1 sites y S
```

The source degree parameter is `ε`. The common spatial reserve is explicit through `κ,η,a`. The bound applies to the unweighted signed coefficients after phase splitting at `p`, and continuity concerns the same witness series.
-/
