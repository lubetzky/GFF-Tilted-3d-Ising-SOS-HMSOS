-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-! # Pinned rooted-tree integrals in the plane

The all-site bound behind the torus-to-plane transfer.
The configurations are maps `Fin m → ℝ²`, the root is pinned at the origin and every
other site carries Lebesgue measure (`referencePlanar_pinnedPi`).

* `referencePlanar_pinnedTree_lintegral`: integrating a product of edge factors
 `g_i(x_i - x_{p(i)})` along a rooted tree, leaves first, gives `∏ᵢ ∫ g_i`.
* `referencePlanar_exists_wrap`: every displacement is moved into the central square of
 side `L` by a lattice vector, which is one of the nine near shifts when the
 displacement has size at most `L`.
* `referencePlanar_lineSystem_tail`: for a connected system of lines whose values are
 `L`-periodic and dominated on the central square by a fixed integrable profile, the
 mass of the central configurations having a site outside the ball of radius `R` is
 bounded by `U R`, with `U R → 0`, uniformly in `L` (spanning tree, a long tree edge on
 the complement, leaf-first integration).
-/

public section

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The pinned product measure on planar configurations: Dirac at the root, Lebesgue
measure at every other site. -/
@[expose] noncomputable def referencePlanar_pinnedPi {m : ℕ} (root : Fin m) :
    Measure (Fin m → ℝ × ℝ) :=
  Measure.pi fun i => if i = root then Measure.dirac (0 : ℝ × ℝ) else volume

private theorem pinned_sigmaFinite {m : ℕ} (root : Fin m) (i : Fin m) :
    SigmaFinite (if i = root then Measure.dirac (0 : ℝ × ℝ) else volume) := by
  split_ifs <;> infer_instance

/-- Almost every pinned configuration has its root at the origin. -/
theorem referencePlanar_pinnedPi_ae_root {m : ℕ} (root : Fin m) :
    ∀ᵐ x ∂referencePlanar_pinnedPi root, x root = 0 := by
  have := pinned_sigmaFinite root
  have h : (if root = root then Measure.dirac (0 : ℝ × ℝ) else volume) {(0 : ℝ × ℝ)}ᶜ = 0 := by
    rw [ite_eq_left rfl, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  have hnull := Measure.pi_eval_preimage_null
    (fun i : Fin m => if i = root then Measure.dirac (0 : ℝ × ℝ) else volume) h
  refine measure_mono_null (fun x hx => ?_) hnull
  simpa using hx

/-- **Leaf-first integration along a rooted tree.** If every non-root site `i` has a
parent `p i` of strictly smaller rank, then the pinned integral of
`∏ᵢ g_i(x_i - x_{p(i)})` is `∏ᵢ ∫ g_i`. -/
theorem referencePlanar_pinnedTree_lintegral {m : ℕ} (root : Fin m) (rank : Fin m → ℕ)
    (p : {i : Fin m // i ≠ root} → Fin m) (hp : ∀ i, rank (p i) < rank i.val)
    (g : {i : Fin m // i ≠ root} → ℝ × ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i.val - x (p i)) ∂referencePlanar_pinnedPi root =
      ∏ i, ∫⁻ y, g i y := by
  classical
  let μ : Fin m → Measure (ℝ × ℝ) := fun i => if i = root then Measure.dirac 0 else volume
  have : ∀ i, SigmaFinite (μ i) := pinned_sigmaFinite root
  let f : (Fin m → ℝ × ℝ) → ℝ≥0∞ := fun x => ∏ i, g i (x i.val - x (p i))
  have hf : Measurable f := Finset.measurable_prod _ fun i _ =>
    (hg i).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hpne (i : {i : Fin m // i ≠ root}) : p i ≠ i.val := fun h => by
    have := hp i; rw [h] at this; exact lt_irrefl _ this
  -- the marginal over a child-closed set of non-root sites
  have key : ∀ n (s : Finset (Fin m)), s.card = n → root ∉ s →
      (∀ i : {i : Fin m // i ≠ root}, p i ∈ s → i.val ∈ s) → ∀ x,
      (∫⋯∫⁻_s, f ∂μ) x =
        ∏ i, (if i.val ∈ s then ∫⁻ y, g i y else g i (x i.val - x (p i))) := by
    intro n
    induction n with
    | zero =>
      intro s hs _ _ x
      rw [Finset.card_eq_zero.mp hs, lmarginal_empty]
      simp [f]
    | succ n ih =>
      intro s hs hroot hclosed x
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s rank hne
      have hi₀r : i₀ ≠ root := fun h => hroot (h ▸ hi₀)
      set s' := s.erase i₀ with hs'
      have hs'card : s'.card = n := by rw [Finset.card_erase_of_mem hi₀]; omega
      have hi₀s' : i₀ ∉ s' := Finset.notMem_erase _ _
      have hroot' : root ∉ s' := fun h => hroot (Finset.mem_of_mem_erase h)
      have hclosed' : ∀ i : {i : Fin m // i ≠ root}, p i ∈ s' → i.val ∈ s' := by
        intro i hi
        have his := hclosed i (Finset.mem_of_mem_erase hi)
        refine Finset.mem_erase.mpr ⟨fun h => ?_, his⟩
        have h1 := hmin _ (Finset.mem_of_mem_erase hi)
        have h2 := hp i
        rw [h] at h2
        omega
      have hins : s = insert i₀ s' := (Finset.insert_erase hi₀).symm
      rw [hins, lmarginal_insert _ hf hi₀s']
      simp_rw [ih s' hs'card hroot' hclosed']
      let j₀ : {i : Fin m // i ≠ root} := ⟨i₀, hi₀r⟩
      have hμ : μ i₀ = volume := by simp [μ, hi₀r]
      rw [hμ]
      -- split off the factor of `j₀`
      have hsplit (y : ℝ × ℝ) :
          (∏ i, if i.val ∈ s' then ∫⁻ y, g i y else
              g i (update x i₀ y i.val - update x i₀ y (p i))) =
            g j₀ (y - x (p j₀)) * ∏ i ∈ Finset.univ.erase j₀,
              (if i.val ∈ insert i₀ s' then ∫⁻ y, g i y else g i (x i.val - x (p i))) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        · rw [ite_eq_right hi₀s']
          simp only [j₀, update_self]
          rw [update_of_ne (hpne j₀)]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i.val ≠ i₀ := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
          by_cases h' : i.val ∈ s'
          · rw [ite_eq_left h', ite_eq_left (Finset.mem_insert_of_mem h')]
          · have hns : i.val ∉ insert i₀ s' := by
              simp only [Finset.mem_insert, not_or]; exact ⟨hij, h'⟩
            rw [ite_eq_right h', ite_eq_right hns, update_of_ne hij]
            have hpi : p i ≠ i₀ := by
              intro hpi
              exact hns (hins ▸ hclosed i (hpi ▸ hi₀))
            rw [update_of_ne hpi]
      simp_rw [hsplit]
      rw [lintegral_mul_const _ (show Measurable fun y : ℝ × ℝ => g j₀ (y - x (p j₀)) from
          (hg j₀).comp (measurable_id.sub_const _)),
        lintegral_sub_right_eq_self (fun y => g j₀ y) (x (p j₀)),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => if i.val ∈ insert i₀ s' then ∫⁻ y, g i y else g i (x i.val - x (p i)))
          (Finset.mem_univ j₀)]
      simp [j₀]
  have hall (i : {i : Fin m // i ≠ root}) : i.val ∈ Finset.univ.erase root :=
    Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
  change ∫⁻ x, f x ∂Measure.pi μ = _
  rw [lintegral_eq_lmarginal_univ (0 : Fin m → ℝ × ℝ),
    ← Finset.insert_erase (Finset.mem_univ root), lmarginal_insert _ hf (Finset.notMem_erase _ _)]
  simp_rw [key _ _ rfl (Finset.notMem_erase _ _) (fun i _ => hall i), ite_eq_left (hall _)]
  simp [μ]

/-! ### Lattice wrapping -/

/-- The nine lattice vectors with coordinates in `{-1, 0, 1}`. -/
@[expose] def referencePlanar_nearShifts : Finset (ℤ × ℤ) :=
  Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1

/-- The lattice vector `L z` of the square lattice of side `L`. -/
@[expose] noncomputable def referencePlanar_shift (L : ℝ) (z : ℤ × ℤ) : ℝ × ℝ :=
  (L * z.1, L * z.2)

theorem referencePlanar_shift_add (L : ℝ) (z w : ℤ × ℤ) :
    referencePlanar_shift L (z + w) = referencePlanar_shift L z + referencePlanar_shift L w := by
  ext <;> simp [referencePlanar_shift] <;> ring

theorem referencePlanar_shift_neg (L : ℝ) (z : ℤ × ℤ) :
    referencePlanar_shift L (-z) = -referencePlanar_shift L z := by
  ext <;> simp [referencePlanar_shift]

theorem referencePlanar_shift_zero (L : ℝ) : referencePlanar_shift L 0 = 0 := by
  ext <;> simp [referencePlanar_shift]

theorem referencePlanar_neg_mem_nearShifts {z : ℤ × ℤ} (hz : z ∈ referencePlanar_nearShifts) :
    -z ∈ referencePlanar_nearShifts := by
  simp only [referencePlanar_nearShifts, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg,
    Prod.snd_neg] at hz ⊢
  omega

/-- The wrapped majorant `Σ_{z near} g(d + L z)`. -/
@[expose] noncomputable def referencePlanar_wrapMajorant (g : ℝ × ℝ → ℝ≥0∞) (L : ℝ)
    (d : ℝ × ℝ) : ℝ≥0∞ :=
  ∑ z ∈ referencePlanar_nearShifts, g (d + referencePlanar_shift L z)

theorem referencePlanar_wrapMajorant_neg (g : ℝ × ℝ → ℝ≥0∞) (hg : ∀ y, g (-y) = g y) (L : ℝ)
    (d : ℝ × ℝ) : referencePlanar_wrapMajorant g L (-d) = referencePlanar_wrapMajorant g L d := by
  unfold referencePlanar_wrapMajorant
  refine Finset.sum_nbij' Neg.neg Neg.neg (fun z hz => referencePlanar_neg_mem_nearShifts hz)
    (fun z hz => referencePlanar_neg_mem_nearShifts hz) (fun z _ => neg_neg z)
    (fun z _ => neg_neg z) fun z _ => ?_
  rw [← hg, referencePlanar_shift_neg, neg_add, neg_neg]

private theorem exists_int_wrap {L : ℝ} (hL : 0 < L) (t : ℝ) :
    ∃ n : ℤ, |t + L * n| ≤ L / 2 ∧ (|t| ≤ L → n ∈ Finset.Icc (-1 : ℤ) 1) := by
  have hr := abs_sub_round (t / L)
  refine ⟨-round (t / L), ?_, fun ht => ?_⟩
  · have he : t + L * ((-round (t / L) : ℤ) : ℝ) = L * (t / L - round (t / L)) := by
      push_cast; field_simp; ring
    rw [he, abs_mul, abs_of_pos hL]
    nlinarith
  · have h1 : |t / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL]; exact ht
    have h2 : |((round (t / L) : ℤ) : ℝ)| < 2 := by
      have h3 : ((round (t / L) : ℤ) : ℝ) = t / L - (t / L - round (t / L)) := by ring
      rw [h3]
      linarith [abs_sub (t / L) (t / L - round (t / L))]
    have h4 : |round (t / L)| < 2 := by
      have : ((|round (t / L)| : ℤ) : ℝ) < 2 := by rw [Int.cast_abs]; exact h2
      exact_mod_cast this
    rw [abs_lt] at h4
    simp only [Finset.mem_Icc]
    omega

/-- **Wrapping.** Every displacement is moved into the central square by a lattice
vector, which is a near shift when the displacement has size at most `L`. -/
theorem referencePlanar_exists_wrap {L : ℝ} (hL : 0 < L) (d : ℝ × ℝ) :
    ∃ z : ℤ × ℤ, ‖d + referencePlanar_shift L z‖ ≤ L / 2 ∧
      (‖d‖ ≤ L → z ∈ referencePlanar_nearShifts) := by
  obtain ⟨n₁, h₁, h₁'⟩ := exists_int_wrap hL d.1
  obtain ⟨n₂, h₂, h₂'⟩ := exists_int_wrap hL d.2
  refine ⟨(n₁, n₂), ?_, fun hd => ?_⟩
  · rw [Prod.norm_def]
    simp only [Prod.fst_add, Prod.snd_add, referencePlanar_shift, Real.norm_eq_abs]
    exact max_le h₁ h₂
  · have hd1 : |d.1| ≤ L := (norm_fst_le d).trans hd
    have hd2 : |d.2| ≤ L := (norm_snd_le d).trans hd
    exact Finset.mem_product.mpr ⟨h₁' hd1, h₂' hd2⟩

private theorem abs_le_abs_add_int_mul {L a : ℝ} (hL : 0 < L) (ha : |a| ≤ L / 2) (n : ℤ) :
    |a| ≤ |a + L * n| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : L ≤ |L * n| := by rw [abs_mul, abs_of_pos hL]; nlinarith
    have h3 : |L * n| ≤ |a + L * n| + |a| := by
      calc |L * n| = |(a + L * n) - a| := by ring_nf
        _ ≤ |a + L * n| + |a| := abs_sub _ _
    linarith

/-- A central point is at least as close to the origin as each of its lattice images. -/
theorem referencePlanar_norm_le_norm_add_shift {L : ℝ} (hL : 0 < L) {x : ℝ × ℝ}
    (hx : ‖x‖ ≤ L / 2) (w : ℤ × ℤ) : ‖x‖ ≤ ‖x + referencePlanar_shift L w‖ := by
  have hx1 : |x.1| ≤ L / 2 := (norm_fst_le x).trans hx
  have hx2 : |x.2| ≤ L / 2 := (norm_snd_le x).trans hx
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_add, Prod.snd_add, referencePlanar_shift, Real.norm_eq_abs]
  exact max_le_max (abs_le_abs_add_int_mul hL hx1 _) (abs_le_abs_add_int_mul hL hx2 _)

/-! ### The uniform tail of a connected line system -/

/-- A line system whose lines are bounded by `B` costs at most `B^{#lines}` beyond an
injectively chosen subfamily of its lines. -/
private theorem prod_le_pow_mul_prod_of_injective {Λ N : Type*} [Fintype Λ] [Fintype N]
    (φ : Λ → ℝ≥0∞) (B : ℝ≥0∞) (hB1 : 1 ≤ B) (hφ : ∀ l, φ l ≤ B) (ℓ : N → Λ)
    (hℓ : Injective ℓ) : ∏ l, φ l ≤ B ^ Fintype.card Λ * ∏ i, φ (ℓ i) := by
  classical
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image ℓ), Finset.prod_image fun i _ j _ h => hℓ h,
    mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc ∏ l ∈ (Finset.univ.image ℓ)ᶜ, φ l ≤ ∏ _l ∈ (Finset.univ.image ℓ)ᶜ, B :=
        Finset.prod_le_prod fun l _ => hφ l
    _ = B ^ (Finset.univ.image ℓ)ᶜ.card := Finset.prod_const _
    _ ≤ B ^ Fintype.card Λ := pow_le_pow_right₀ hB1 (Finset.card_le_univ _)

/-- **The uniform tail of a connected line system** ( B(5): "on the complement ... some
line of a spanning tree of the graph has length at least ..."). Let the lines `l` join the
sites `ends l`, forming a connected graph, let `g` be an even integrable profile bounded by
`B ≥ 1`. There is `U` with `U R → 0` such that for every side `L > 0` and every family of
line values `V l` that are `L`-periodic and dominated by `g` on the central square, the
pinned mass of the central configurations having a site outside the ball of radius `R` is
at most `U R`. -/
theorem referencePlanar_lineSystem_tail {m : ℕ} (root : Fin m) {Λ : Type*} [Fintype Λ]
    (ends : Λ → Fin m × Fin m)
    (hconn : (SimpleGraph.fromRel fun σ τ => ∃ l, ends l = (σ, τ)).Connected)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) (hgi : ∫⁻ y, g y ≠ ∞) (hge : ∀ y, g (-y) = g y)
    (B : ℝ≥0∞) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hgB : ∀ y, g y ≤ B) :
    ∃ U : ℕ → ℝ≥0∞, Tendsto U atTop (𝓝 0) ∧
      ∀ L : ℝ, 0 < L → ∀ V : Λ → ℝ × ℝ → ℝ≥0∞,
        (∀ l d z, V l (d + referencePlanar_shift L z) = V l d) →
        (∀ l d, ‖d‖ ≤ L / 2 → V l d ≤ g d) → ∀ R : ℕ,
        ∫⁻ x in (Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) R)ᶜ,
          (Set.univ.pi fun i => if i = root then Set.univ else
              Metric.closedBall (0 : ℝ × ℝ) (L / 2)).indicator
            (fun x => ∏ l, V l (x (ends l).1 - x (ends l).2)) x
          ∂referencePlanar_pinnedPi root ≤ U R := by
  classical
  set Γ := SimpleGraph.fromRel fun σ τ => ∃ l, ends l = (σ, τ) with hΓ
  let N := {i : Fin m // i ≠ root}
  let p : N → Fin m := renormalizedAnchorParent Γ hconn root
  let rank : Fin m → ℕ := fun i => Γ.dist i root
  have hp : ∀ i : N, rank (p i) < rank i.val := renormalizedAnchorParent_decreases Γ hconn root
  have hadj : ∀ i : N, ∃ l, ends l = (i.val, p i) ∨ ends l = (p i, i.val) := by
    intro i
    have h := (SimpleGraph.fromRel_adj _ _ _).mp (renormalizedAnchorParent_adj Γ hconn root i)
    rcases h.2 with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨l, Or.inl hl⟩
    · exact ⟨l, Or.inr hl⟩
  choose ℓ hℓ using hadj
  have hinj : Injective ℓ := by
    intro i i' h
    have h1 := hℓ i
    have h2 := hℓ i'
    rw [h] at h1
    have a := hp i
    have b := hp i'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
      simp only [Prod.mk.injEq] at h2
    · exact Subtype.ext h2.1
    · rw [← h2.1] at b; rw [h2.2] at a; omega
    · rw [← h2.2] at b; rw [h2.1] at a; omega
    · exact Subtype.ext h2.2
  let D : ℕ := ∑ i, rank i
  have hD : ∀ i, (rank i : ℝ) ≤ D := fun i => by
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (rank j)) (Finset.mem_univ i)
  -- the long-edge alternative on the complement of a ball
  have htail : ∀ (L : ℝ) (x : Fin m → ℝ × ℝ) (R : ℕ), 0 < L → x root = 0 →
      (∀ i, ‖x i‖ ≤ L / 2) → (∃ i, (R : ℝ) < ‖x i‖) → ∀ z : N → ℤ × ℤ,
      ∃ i₀ : N, (R : ℝ) / (D + 1) < ‖x i₀.val - x (p i₀) + referencePlanar_shift L (z i₀)‖ := by
    intro L x R hL hx0 hxc hxR z
    by_contra hcon
    push Not at hcon
    set ρ : ℝ := (R : ℝ) / (D + 1) with hρdef
    have hρ : 0 ≤ ρ := by positivity
    have hreach : ∀ n, ∀ i, rank i = n →
        ∃ w : ℤ × ℤ, ‖x i + referencePlanar_shift L w‖ ≤ n * ρ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        by_cases hir : i = root
        · refine ⟨0, ?_⟩
          rw [hir, hx0, referencePlanar_shift_zero, add_zero, norm_zero]
          positivity
        · let i' : N := ⟨i, hir⟩
          have hlt : rank (p i') < n := hi ▸ hp i'
          obtain ⟨w, hw⟩ := ih (rank (p i')) hlt (p i') rfl
          refine ⟨w + z i', ?_⟩
          have he : x i + referencePlanar_shift L (w + z i') =
              (x (p i') + referencePlanar_shift L w) +
                (x i'.val - x (p i') + referencePlanar_shift L (z i')) := by
            rw [referencePlanar_shift_add]; abel
          rw [he]
          have hn : (rank (p i') : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          calc _ ≤ ‖x (p i') + referencePlanar_shift L w‖ +
                ‖x i'.val - x (p i') + referencePlanar_shift L (z i')‖ := norm_add_le _ _
            _ ≤ rank (p i') * ρ + ρ := add_le_add hw (hcon i')
            _ ≤ n * ρ := by nlinarith
    obtain ⟨i, hi⟩ := hxR
    obtain ⟨w, hw⟩ := hreach _ i rfl
    have hxi := referencePlanar_norm_le_norm_add_shift hL (hxc i) w
    have hDρ : (D : ℝ) * ρ ≤ R := by
      rw [hρdef, show (D : ℝ) * ((R : ℝ) / (D + 1)) = R * (D / (D + 1)) by ring]
      exact mul_le_of_le_one_right (Nat.cast_nonneg R)
        ((div_le_one (by positivity)).mpr (by linarith))
    have := mul_le_mul_of_nonneg_right (hD i) hρ
    linarith
  -- the bound `U`
  let I : ℝ≥0∞ := ∫⁻ y, g y
  let T : ℕ → ℝ≥0∞ := fun R => ∫⁻ y, {y : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖y‖}.indicator g y
  let Z := Fintype.piFinset fun _ : N => referencePlanar_nearShifts
  let U : ℕ → ℝ≥0∞ := fun R =>
    B ^ Fintype.card Λ * ∑ z ∈ Z, ∑ i₀ : N, ∏ i : N, (if i = i₀ then T R else I)
  have hTm (R : ℕ) : Measurable ({y : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖y‖}.indicator g) :=
    hg.indicator (measurableSet_lt measurable_const continuous_norm.measurable)
  have hT : Tendsto T atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ)))
      (F := fun R : ℕ => {y : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖y‖}.indicator g) (f := fun _ => 0)
      g hTm (fun R => Eventually.of_forall fun y => indicator_le_self _ _ y) hgi
      (Eventually.of_forall fun y => ?_)
    · simpa using h
    · have hev : ∀ᶠ R : ℕ in atTop, ‖y‖ ≤ (R : ℝ) / (D + 1) := by
        have ht : Tendsto (fun R : ℕ => (R : ℝ) / (D + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
        exact ht.eventually_ge_atTop _
      refine tendsto_const_nhds.congr' (hev.mono fun R hR => ?_)
      dsimp only
      rw [indicator_of_notMem (show y ∉ {y : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖y‖} from not_lt.mpr hR)]
  have hprod (R : ℕ) (i₀ : N) :
      ∏ i : N, (if i = i₀ then T R else I) = T R * I ^ (Fintype.card N - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    congr 1
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi),
      Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hIp : I ^ (Fintype.card N - 1) ≠ ∞ := ENNReal.pow_ne_top hgi
  have hU : Tendsto U atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) =
        B ^ Fintype.card Λ * ∑ z ∈ Z, ∑ i₀ : N, 0 * I ^ (Fintype.card N - 1) := by
      simp
    rw [h0]
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun z _ =>
      tendsto_finsetSum _ fun i₀ _ => ?_) (Or.inr (ENNReal.pow_ne_top hB))
    simp_rw [hprod]
    exact ENNReal.Tendsto.mul_const hT (Or.inr hIp)
  refine ⟨U, hU, fun L hL V hper hcen R => ?_⟩
  have hVB : ∀ l d, V l d ≤ B := fun l d => by
    obtain ⟨z, hz, -⟩ := referencePlanar_exists_wrap hL d
    rw [← hper l d z]
    exact (hcen l _ hz).trans (hgB _)
  have hVΨ : ∀ l d, ‖d‖ ≤ L → V l d ≤ referencePlanar_wrapMajorant g L d := fun l d hd => by
    obtain ⟨z, hz, hz9⟩ := referencePlanar_exists_wrap hL d
    rw [← hper l d z]
    exact (hcen l _ hz).trans (Finset.single_le_sum
      (f := fun z => g (d + referencePlanar_shift L z)) (fun _ _ => zero_le) (hz9 hd))
  let g' : (N → ℤ × ℤ) → N → N → ℝ × ℝ → ℝ≥0∞ := fun z i₀ i y =>
    if i = i₀ then {w : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖w‖}.indicator g
      (y + referencePlanar_shift L (z i))
    else g (y + referencePlanar_shift L (z i))
  have hg'm (z : N → ℤ × ℤ) (i₀ i : N) : Measurable (g' z i₀ i) := by
    dsimp only [g']
    split_ifs
    · exact (hTm R).comp (measurable_id.add_const _)
    · exact hg.comp (measurable_id.add_const _)
  have hg'int (z : N → ℤ × ℤ) (i₀ i : N) :
      ∫⁻ y, g' z i₀ i y = if i = i₀ then T R else I := by
    dsimp only [g']
    split_ifs
    · exact lintegral_add_right_eq_self
        (fun w => {w : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖w‖}.indicator g w) _
    · exact lintegral_add_right_eq_self g _
  have hPm (z : N → ℤ × ℤ) (i₀ : N) :
      Measurable fun x : Fin m → ℝ × ℝ => ∏ i : N, g' z i₀ i (x i.val - x (p i)) :=
    Finset.measurable_prod _ fun i _ =>
      (hg'm z i₀ i).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  let box : Set (Fin m → ℝ × ℝ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) R
  have hbox : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ᵐ x ∂referencePlanar_pinnedPi root,
      boxᶜ.indicator ((Set.univ.pi fun i => if i = root then Set.univ else
              Metric.closedBall (0 : ℝ × ℝ) (L / 2)).indicator
            (fun x => ∏ l, V l (x (ends l).1 - x (ends l).2))) x ≤
        B ^ Fintype.card Λ * ∑ z ∈ Z, ∑ i₀ : N, ∏ i : N, g' z i₀ i (x i.val - x (p i)) := by
    filter_upwards [referencePlanar_pinnedPi_ae_root root] with x hx0
    by_cases hxR : x ∈ box
    · rw [indicator_of_notMem (by simpa using hxR)]; exact zero_le
    by_cases hxc : x ∈ Set.univ.pi fun i => if i = root then Set.univ else
        Metric.closedBall (0 : ℝ × ℝ) (L / 2)
    swap
    · rw [indicator_of_mem (show x ∈ boxᶜ from hxR), indicator_of_notMem hxc]; exact zero_le
    rw [indicator_of_mem (show x ∈ boxᶜ from hxR), indicator_of_mem hxc]
    have hcen' : ∀ i, ‖x i‖ ≤ L / 2 := fun i => by
      by_cases hir : i = root
      · rw [hir, hx0, norm_zero]; positivity
      · have := hxc i (Set.mem_univ i)
        simpa [hir] using this
    have hdiff : ∀ σ τ, ‖x σ - x τ‖ ≤ L := fun σ τ =>
      (norm_sub_le _ _).trans (by linarith [hcen' σ, hcen' τ])
    have hxR' : ∃ i, (R : ℝ) < ‖x i‖ := by
      simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall,
        dist_zero_right, not_forall, not_le] at hxR
      exact hxR
    calc ∏ l, V l (x (ends l).1 - x (ends l).2)
        ≤ B ^ Fintype.card Λ * ∏ i : N, V (ℓ i) (x (ends (ℓ i)).1 - x (ends (ℓ i)).2) :=
          prod_le_pow_mul_prod_of_injective (fun l => V l (x (ends l).1 - x (ends l).2)) B hB1
            (fun l => hVB _ _) ℓ hinj
      _ ≤ B ^ Fintype.card Λ * ∏ i : N, referencePlanar_wrapMajorant g L (x i.val - x (p i)) := by
          gcongr with i
          rcases hℓ i with h | h <;> rw [h]
          · exact hVΨ _ _ (hdiff _ _)
          · rw [← referencePlanar_wrapMajorant_neg g hge, neg_sub]
            exact hVΨ _ _ (hdiff _ _)
      _ = B ^ Fintype.card Λ *
            ∑ z ∈ Z, ∏ i : N, g (x i.val - x (p i) + referencePlanar_shift L (z i)) := by
          unfold referencePlanar_wrapMajorant
          rw [Finset.prod_univ_sum]
      _ ≤ B ^ Fintype.card Λ * ∑ z ∈ Z, ∑ i₀ : N, ∏ i : N, g' z i₀ i (x i.val - x (p i)) := by
          gcongr with z hz
          obtain ⟨i₀, hi₀⟩ := htail L x R hL hx0 hcen' hxR' z
          refine le_trans (le_of_eq ?_)
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i₀))
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [g']
          split_ifs with h
          · subst h
            rw [indicator_of_mem (show _ ∈ {w : ℝ × ℝ | (R : ℝ) / (D + 1) < ‖w‖} from hi₀)]
          · rfl
  calc _ = ∫⁻ x, boxᶜ.indicator ((Set.univ.pi fun i => if i = root then Set.univ else
              Metric.closedBall (0 : ℝ × ℝ) (L / 2)).indicator
            (fun x => ∏ l, V l (x (ends l).1 - x (ends l).2))) x ∂referencePlanar_pinnedPi root :=
        (lintegral_indicator hbox.compl _).symm
    _ ≤ ∫⁻ x, B ^ Fintype.card Λ * ∑ z ∈ Z, ∑ i₀ : N, ∏ i : N, g' z i₀ i (x i.val - x (p i))
          ∂referencePlanar_pinnedPi root := lintegral_mono_ae hpt
    _ = U R := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hB),
          lintegral_finsetSum _ fun z _ => Finset.measurable_sum _ fun i₀ _ => hPm z i₀]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [lintegral_finsetSum _ fun i₀ _ => hPm z i₀]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [referencePlanar_pinnedTree_lintegral root rank p hp _ (hg'm z i₀)]
        exact Finset.prod_congr rfl fun i _ => hg'int z i₀ i

end TiltedIsing.Impl.RG
