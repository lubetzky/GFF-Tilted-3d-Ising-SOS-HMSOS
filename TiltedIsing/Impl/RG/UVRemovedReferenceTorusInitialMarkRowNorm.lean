-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
public import TiltedIsing.Impl.RG.JetKernelLocalWords
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # The initial marks in the quotient row norm

* The label convention. A reference label is a pair
 `(chirality, colour): Bool × Bool`. Chirality `true` is `ω = +`: the
 Dirac dispersion `referenceDensityDiracDispersion true p` is
 `-i p₁ + p₂`. Colour `true` is the field `psiB`, whose position probe at
 `x` carries the phase `e^{-ik·x}` (`referenceDensityTorusRawFourierPhase`);
 colour `false` (`psiW`) carries `e^{+ik·x}`. Fields are matched
 by phase with the labels `a = 2·flavor + colour` (flavor `0` is
 `ω = +`, colour `0` is black with phase `e^{+ip·x}`). Hence the
 reference colour `true` goes to the colour `1` and the reference
 colour `false` to the colour `0`. The intertwining identity for the
 signed momenta is `referenceTorus_labelToJet_phase`.
* The weights. The quotient jet distance of two classes is at most the
 torus distance of their sites, and the square root of a pairwise
 distance is at most the Steiner length. Thus the stretched exponential
 weight of `finiteVolumeJetRowNorm` is at most the Steiner tuple weight
 whenever `κ' √s ≤ 2κ`.
* The bound. The derivative-free kernel built from the root-pinned
 rows has quotient row norm at most the degree sum of
 `B ^ (n + 2) ∫⁻ Steiner d|μ|`, with the same `B` as
 `referenceTorus_initialMarkRow_sampler_weighted_le`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The reference label `(chirality, colour)` as a label
`2·flavor + colour`. Chirality `true` (`ω = +`) is flavor `0`; the
reference colour `true` (phase `e^{-ik·x}`) is the colour `1`. -/
@[expose] def referenceTorus_labelToJet (l : Bool × Bool) : Fin 4 :=
  ⟨2 * (if l.1 then 0 else 1) + (if l.2 then 1 else 0), by split_ifs <;> omega⟩

/-- The inverse of the label map. -/
@[expose] def referenceTorus_jetToLabel (a : Fin 4) : Bool × Bool :=
  (decide (a.val / 2 = 0), decide (a.val % 2 = 1))

/-- The label map is a bijection between the two label alphabets. -/
@[expose] def referenceTorus_labelEquiv : Bool × Bool ≃ Fin 4 where
  toFun := referenceTorus_labelToJet
  invFun := referenceTorus_jetToLabel
  left_inv l := by
    rcases l with ⟨_ | _, _ | _⟩ <;> rfl
  right_inv a := by
    fin_cases a <;> rfl

/-- The flavor of the image of a reference label is `0` exactly for
chirality `true` (`ω = +`). -/
theorem referenceTorus_labelToJet_flavor (l : Bool × Bool) :
    infraredLabelFlavor (referenceTorus_labelToJet l) = if l.1 then 0 else 1 := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rfl

/-- The intertwining identity: the phase of the reference
position field of label `l` at the antiperiodic mode `k` is the plane
wave of the signed momentum of the image label. -/
theorem referenceTorus_labelToJet_phase (L : ℝ) (k : ℤ × ℤ) (l : Bool × Bool)
    (y : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase L k (if l.2 then y else -y)) =
      Complex.exp (Complex.I * (momentumPairing (infraredSignedMomentum
        (referenceTorus_labelToJet l) (referenceDensityShellMomentum L k)) y : ℂ)) := by
  congr 1
  rcases l with ⟨_ | _, _ | _⟩ <;>
    simp [referenceTorus_labelToJet, referenceDensityTorusRawFourierPhase,
      infraredSignedMomentum, momentumPairing] <;> ring

/-- The quotient jet distance of the difference of two classes is at
most the torus distance of their sites, when every torus period of the
lattice lies in `Γ`. -/
theorem referenceTorus_jetDistance_le_dist (L : ℝ) [Fact (0 < L)]
    (Γ : AddSubgroup (ℤ × ℤ))
    (hper : ∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
      ∃ γ : Γ, δ = rgIntegerDisplacement γ.val)
    (a b : (ℤ × ℤ) ⧸ Γ) :
    finiteVolumeJetDistance Γ (a - b) ≤
      dist (referenceTorus_quotientSite L Γ a) (referenceTorus_quotientSite L Γ b) := by
  let E := infraredTorusImageEquiv Γ
  let x := E (a, 0) - E (b, 0)
  let d := rgIntegerDisplacement x
  have hdisp (u v : ℤ × ℤ) :
      rgIntegerDisplacement (u - v) = rgIntegerDisplacement u - rgIntegerDisplacement v := by
    ext <;> simp [rgIntegerDisplacement]
  have hx : (x : (ℤ × ℤ) ⧸ Γ) = a - b := by
    change QuotientAddGroup.mk' Γ (E (a, 0) - E (b, 0)) = a - b
    rw [map_sub]
    exact congrArg₂ (· - ·) (infraredTorusImageEquiv_quotient Γ a 0)
      (infraredTorusImageEquiv_quotient Γ b 0)
  have hdist : dist (referenceTorus_quotientSite L Γ a) (referenceTorus_quotientSite L Γ b) =
      ‖referenceUV_toSquareTorus L d‖ := by
    rw [dist_eq_norm]
    unfold referenceTorus_quotientSite
    rw [show d = rgIntegerDisplacement (E (a, 0)) - rgIntegerDisplacement (E (b, 0)) from
      hdisp _ _]
    rfl
  let m₁ := round (L⁻¹ * d.1)
  let m₂ := round (L⁻¹ * d.2)
  let δ : ℝ × ℝ := ((m₁ : ℝ) * L, (m₂ : ℝ) * L)
  have hδ : referenceUV_toSquareTorus L δ = 0 := by
    have h1 : ((((m₁ : ℝ) * L : ℝ)) : AddCircle L) = 0 :=
      (AddCircle.coe_eq_zero_iff L).mpr ⟨m₁, by simp [zsmul_eq_mul]⟩
    have h2 : ((((m₂ : ℝ) * L : ℝ)) : AddCircle L) = 0 :=
      (AddCircle.coe_eq_zero_iff L).mpr ⟨m₂, by simp [zsmul_eq_mul]⟩
    change ((((m₁ : ℝ) * L : ℝ) : AddCircle L), (((m₂ : ℝ) * L : ℝ) : AddCircle L)) = 0
    rw [h1, h2]
    rfl
  obtain ⟨γ, hγ⟩ := hper δ hδ
  have hy : ((x - γ.val : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = a - b := by
    change QuotientAddGroup.mk' Γ (x - γ.val) = a - b
    rw [map_sub]
    change (x : (ℤ × ℤ) ⧸ Γ) - (γ.val : (ℤ × ℤ) ⧸ Γ) = a - b
    rw [hx, (QuotientAddGroup.eq_zero_iff _).mpr γ.property, sub_zero]
  have hle := finiteVolumeJetDistance_le_lift Γ (x - γ.val)
  rw [hy] at hle
  refine hle.trans_eq ?_
  rw [hdist, hdisp, ← hγ]
  change max |d.1 - (m₁ : ℝ) * L| |d.2 - (m₂ : ℝ) * L| =
    max ‖((d.1 : ℝ) : AddCircle L)‖ ‖((d.2 : ℝ) : AddCircle L)‖
  rw [AddCircle.norm_eq, AddCircle.norm_eq]

/-- The stretched exponential weight of the quotient row norm is at
most the torus Steiner weight of the sites, when `κ' √s ≤ 2κ`. -/
theorem referenceTorus_jetRowWeight_le (L : ℝ) [Fact (0 < L)]
    (Γ : AddSubgroup (ℤ × ℤ))
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (hper : ∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
      ∃ γ : Γ, δ = rgIntegerDisplacement γ.val)
    {n : ℕ} (q : Fin n → (ℤ × ℤ) ⧸ Γ) (κ κ' s : ℝ) (hκ' : 0 ≤ κ') (hs : 0 ≤ s)
    (hκs : κ' * Real.sqrt s ≤ 2 * κ) :
    Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ
        (Fin.cons 0 q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ))) ≤
      (letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _;
        referenceUV_steinerTupleWeight κ
          (Fin.cons 0 (referenceTorus_quotientSite L Γ ∘ q) :
            Fin (n + 1) → ReferenceUVSquareTorus L)) := by
  let _ : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
  let p := referenceTorus_quotientSite L Γ
  let x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ := Fin.cons 0 q
  let P : Fin (n + 1) → ReferenceUVSquareTorus L := Fin.cons 0 (p ∘ q)
  have hp0 : p 0 = 0 := referenceTorus_quotientSite_zero L Γ hΓ
  have hPx (i : Fin (n + 1)) : P i = p (x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [P, x, Fin.cons_zero, hp0]
    · simp only [P, x, Fin.cons_succ, Function.comp_apply]
  let X : Finset (ReferenceUVSquareTorus L) := Finset.univ.image P
  let S := referenceUV_steinerLength X
  have hX : X.Nonempty := ⟨P 0, Finset.mem_image_of_mem P (Finset.mem_univ 0)⟩
  have hS : 0 ≤ S := referenceUV_steinerLength_nonneg X hX
  have hpair (i j : Fin (n + 1)) : finiteVolumeJetDistance Γ (x i - x j) ≤ S ^ 2 := by
    have h1 := referenceTorus_jetDistance_le_dist L Γ hper (x i) (x j)
    have h2 : Real.sqrt (dist (P i) (P j)) ≤ S :=
      referenceUV_sqrt_dist_le_steinerLength (Finset.mem_image_of_mem P (Finset.mem_univ i))
        (Finset.mem_image_of_mem P (Finset.mem_univ j))
    rw [hPx, hPx] at h2
    have h3 : dist (p (x i)) (p (x j)) ≤ S ^ 2 := by
      have := Real.sq_sqrt (dist_nonneg (x := p (x i)) (y := p (x j)))
      nlinarith [Real.sqrt_nonneg (dist (p (x i)) (p (x j)))]
    exact h1.trans h3
  have hdiam : finiteVolumeJetDiameter Γ x ≤ S ^ 2 := by
    unfold finiteVolumeJetDiameter
    have hsup : (Finset.univ.sup fun ij : Fin (n + 1) × Fin (n + 1) =>
        Real.toNNReal (finiteVolumeJetDistance Γ (x ij.1 - x ij.2))) ≤ Real.toNNReal (S ^ 2) :=
      Finset.sup_le fun ij _ => Real.toNNReal_le_toNNReal (hpair ij.1 ij.2)
    have := NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal _ (sq_nonneg S)] at this
  have hsqrt : Real.sqrt (s * finiteVolumeJetDiameter Γ x) ≤ Real.sqrt s * S := by
    rw [Real.sqrt_mul hs]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg s)
    calc Real.sqrt (finiteVolumeJetDiameter Γ x) ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hdiam
      _ = S := Real.sqrt_sq hS
  have hexp : κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ x) ≤ 2 * κ * S := by
    calc κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ x) ≤ κ' * (Real.sqrt s * S) :=
          mul_le_mul_of_nonneg_left hsqrt hκ'
      _ = (κ' * Real.sqrt s) * S := by ring
      _ ≤ 2 * κ * S := mul_le_mul_of_nonneg_right hκs hS
  change Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ x)) ≤
    (1 + Metric.diam (X : Set (ReferenceUVSquareTorus L))) ^ 2 * Real.exp (2 * κ * S)
  have hone : 1 ≤ (1 + Metric.diam (X : Set (ReferenceUVSquareTorus L))) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg)
  calc Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ x)) ≤ Real.exp (2 * κ * S) :=
        Real.exp_le_exp.mpr hexp
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hone

/-- The derivative-free marked kernel of a family of pinned lifted
measures indexed by label words: the root-pinned row of the measure
of the label word, and `0` on words with a derivative label. -/
@[expose] noncomputable def referenceTorus_initialMarkKernel
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 2) → Fin 4) → VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : ℂ := by
  classical
  exact if ∀ i, (a i).2 = JetMultiIndex.zero then
    referenceTorus_initialMarkRow L Γ τ k (n := n + 1) (μ n fun i => (a i).1) q
  else 0

/-- The derivative-free label words are the image of the colour
words, injectively. -/
theorem referenceTorus_zeroJetWord_injective (m : ℕ) :
    Function.Injective (fun α : Fin m → Fin 4 => fun i => ((α i, JetMultiIndex.zero) : JetLeg)) :=
  fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i)

/-- Initial marks in the quotient row norm. For the actual
sampler on a commensurate torus whose integer periods are exactly `Γ`,
the derivative-free kernel of root-pinned rows has
`finiteVolumeJetRowNorm` at most the degree sum of
`B ^ (n + 2) ∫⁻ Steiner d|μ|`, for every decay constant `κ'` with
`κ' √s ≤ 2κ`. -/
theorem referenceTorus_initialMarkKernel_rowNorm_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (τ : Γ → ℂ), (∀ b, ‖τ b‖ = 1) →
      ∀ (μ : (n : ℕ) → (Fin (n + 2) → Fin 4) → VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ),
      (∀ n α, IsFiniteMeasure (μ n α).variation) →
      (∀ n α, ∀ᵐ z ∂(μ n α).variation, z 0 = 0) →
      ∀ κ' ρ s : ℝ, 0 ≤ κ' → 0 ≤ s → κ' * Real.sqrt s ≤ 2 * κ →
      finiteVolumeJetRowNorm Γ (referenceTorus_initialMarkKernel L Γ τ
          (shellInverseFourierInterpolation (renormalizedExternalCutoff D h)) μ) κ' ρ s ≤
        ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          ((Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ * ∑ α : Fin (n + 2) → Fin 4,
            B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂(μ n α).variation) := by
  classical
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_initialMarkRow_sampler_weighted_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc B L _ Γ _ hΓ hper hvol τ hτ μ hfin hpin κ' ρ s hκ' hs hκs
  let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
  let K := referenceTorus_initialMarkKernel L Γ τ k μ
  let p := referenceTorus_quotientSite L Γ
  unfold finiteVolumeJetRowNorm
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  let f : (Fin (n + 2) → JetLeg) → ℝ≥0∞ := fun a => ENNReal.ofReal
    (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ, (s ^ jetWordOrder a *
      Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖)
  let g := fun α : Fin (n + 2) → Fin 4 => fun i => ((α i, JetMultiIndex.zero) : JetLeg)
  have hsupp : Function.support f ⊆ Set.range g := by
    intro a ha
    by_contra hna
    apply ha
    have hz : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by
      intro hall
      exact hna ⟨fun i => (a i).1, funext fun i => Prod.ext rfl (hall i).symm⟩
    have hK (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : K n a q = 0 := by
      change referenceTorus_initialMarkKernel L Γ τ k μ n a q = 0
      unfold referenceTorus_initialMarkKernel
      exact ite_eq_right_of_eq_false _ _ (eq_false hz)
    simp only [f, hK, norm_zero, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero]
  change (∑' a, f a) ≤ _
  rw [← (referenceTorus_zeroJetWord_injective (n + 2)).tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_le_sum fun α _ => ?_
  have hord : jetWordOrder (g α) = 0 := by
    unfold jetWordOrder
    refine Finset.sum_eq_zero fun i _ => ?_
    rfl
  have hKα (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
      K n (g α) q = referenceTorus_initialMarkRow L Γ τ k (n := n + 1) (μ n α) q := by
    change referenceTorus_initialMarkKernel L Γ τ k μ n (g α) q = _
    unfold referenceTorus_initialMarkKernel
    exact ite_eq_left_of_eq_true _ _ (eq_true fun i => rfl)
  have := hfin n α
  have H := hrow D h hd κ hκ hκc L Γ hΓ hper hvol τ hτ (n + 1) (μ n α) (hpin n α)
  refine le_trans ?_ H
  change ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ, (s ^ jetWordOrder (g α) *
      Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
        ‖K n (g α) q‖) ≤ _
  rw [hord, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [hKα, pow_zero, one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (referenceTorus_jetRowWeight_le L Γ hΓ hper q κ κ' s hκ' hs hκs)) le_rfl

/-! ## Statement (helpers, not a source node)

* `referenceTorus_labelEquiv`: reference labels
 `(chirality, colour)` to labels `2·flavor + colour`; chirality
 `true` (`ω = +`) is flavor `0`; the reference colour `true` (`psiB`,
 phase `e^{-ik·x}`) is the colour `1` (white, phase `e^{-ip·x}`).
* `referenceTorus_labelToJet_phase`: the intertwining of the two
 signed-momentum conventions, mode by mode, at every position.
* `referenceTorus_jetDistance_le_dist`, `referenceTorus_jetRowWeight_le`:
 the quotient weight `exp(κ' √(s · diam))` is at most the torus
 Steiner weight of the sites when `κ' √s ≤ 2κ`.
* `referenceTorus_initialMarkKernel_rowNorm_le`: the quotient row norm
 of the derivative-free kernel of root-pinned rows is at most the degree
 sum of `B ^ (n + 2) ∫⁻ Steiner d|μ_{n,α}|`.
* NOT proved here: finiteness of that degree sum for the actual UV-limit
 family (it is the reference-bound norm, summed over degrees), and the torus
 local part.
-/

end TiltedIsing.Impl.RG
