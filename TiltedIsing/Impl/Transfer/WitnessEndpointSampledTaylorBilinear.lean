-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorRows
public import TiltedIsing.Impl.RG.JetKernelSymbol
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # The signed Taylor remainder of a finite marked bilinear -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The relative positions after sampling one leg of the bilinear. In the
second term of the Taylor difference, the preceding leg is already at zero. -/
@[expose] def witnessEndpointSampledTaylorBilinearPositions
    {G : Type*} [Zero G] (p : Fin 2 → G) (i : Fin 2) (y : G) : Fin 2 → G :=
  fun l => if l = i then y else if l.val < i.val then 0 else p l

/-- The signed rows of the first-order Taylor remainder, in the periodic
gauge. The coefficient of the derivative in direction `a` includes the
`a` component of the lift. Colliding positions are added with their signs. -/
@[expose] noncomputable def witnessEndpointSampledTaylorBilinearRows [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : Fin 2 → Fin 4)
    (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ) (m : (Fin 2 → Q[Γ]) → ℂ)
    (i a : Fin 2) (x : Fin 2 → Q[Γ]) : ℂ :=
  ∑ p, ∑ y : Q[Γ],
    if witnessEndpointSampledTaylorBilinearPositions p i y = x then
      (m p * (∏ l, witnessEndpointSampledLiftGauge τ (α l) (z p l))⁻¹) *
        (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ) *
        witnessEndpointSampledTaylorQuotientRow D k Γ τ (α i) (z p i) y *
        (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val),
          witnessEndpointSampledLiftGauge τ (α l) (z p l))
    else 0

private theorem norm_liftGauge
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 4) (z : ℤ × ℤ) :
    ‖witnessEndpointSampledLiftGauge τ α z‖ = 1 := by
  unfold witnessEndpointSampledLiftGauge
  split_ifs <;> simp [hτ]

private theorem directional_eq_sum_leg (α : Fin 4) (v : ℤ × ℤ) (q : ℝ × ℝ) :
    jetDirectionalMultiplier α ⟨(v.1 : ℝ), (v.2 : ℝ)⟩ ⟨q.1, q.2⟩ =
      ∑ a : Fin 2, (jetMomentumCoordinate (rgIntegerDisplacement v) a : ℂ) *
        jetLegMultiplier α (JetMultiIndex.unit a) q := by
  simp only [jetDirectionalMultiplier, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Fin.sum_univ_two, jetLegMultiplier, Fin.prod_univ_two]
  simp [rgIntegerDisplacement, jetMomentumCoordinate, JetMultiIndex.unit]
  ring

private theorem sum_grouped_positions
    {I G R : Type*} [Fintype I] [Fintype G] [CommSemiring R] (p : I → G)
    (c : I → R) (eval : G → R) :
    (∑ x, (∑ j, if p j = x then c j else 0) * eval x) = ∑ j, c j * eval (p j) := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. For an arbitrary signed bilinear at a single
anchor, the full difference from the phase-weighted local jet is
represented by one derivative on the sampled shell. The identity tests
against the actual shifted modes and preserves the two ordered labels.
The two ordered test characters may be chosen independently. -/
theorem witnessEndpoint_sampledTaylorBilinearRows_eval
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ])
    (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ)
    (hz : ∀ p i, (z p i : Q[Γ]) = p i) (m : (Fin 2 → Q[Γ]) → ℂ)
    (χ : Fin 2 → AddChar Q[Γ] ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
    let R := JetSamplingKernel.plateau D.shell k
    (∀ i, ‖(⟨(q i).1, (q i).2⟩ : ℂ)‖ ≤ R) → R ≤ Real.pi →
    let F (i : Fin 2) (x : Q[Γ]) := finiteVolumeBBFCharge (α i) (χ i) (anchor + x)
    let G p := ∏ l, witnessEndpointSampledLiftGauge τ (α l) (z p l)
    (∑ p, m p * (∏ l, F l (p l))) -
        (∑ p, m p * (G p)⁻¹) * (∏ l, F l 0) =
      ∑ i : Fin 2, ∑ a : Fin 2, ∑ p,
        witnessEndpointSampledTaylorBilinearRows D.shell k Γ τ α z m i a p *
          (jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) * ∏ l, F l (p l)) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  intro q R hq hR F G
  let phase (i : Fin 2) (v : ℤ × ℤ) := witnessEndpointSampledLiftGauge τ (α i) v
  let row (p : Fin 2 → Q[Γ]) (i : Fin 2) (y : Q[Γ]) :=
    witnessEndpointSampledTaylorQuotientRow D.shell k Γ τ (α i) (z p i) y
  let dir (p : Fin 2 → Q[Γ]) (i : Fin 2) :=
    jetDirectionalMultiplier (α i) ⟨((z p i).1 : ℝ), ((z p i).2 : ℝ)⟩ ⟨(q i).1, (q i).2⟩
  let rem (p : Fin 2 → Q[Γ]) (i : Fin 2) := ∑ y, row p i y * F i y
  have hTaylor (p : Fin 2 → Q[Γ]) (i : Fin 2) :
      phase i (z p i) * F i (p i) - F i 0 = dir p i * rem p i := by
    simpa only [phase, F, dir, rem, row, hz, add_zero] using
      witnessEndpoint_sampledTwistedTaylor_quotient_at D k Γ τ hτ (α i) (χ i)
        anchor (z p i) (hq i) hR
  have hG (p : Fin 2 → Q[Γ]) : G p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by
    apply norm_ne_zero_iff.mp
    rw [norm_liftGauge τ hτ]
    exact one_ne_zero)
  have hgroup (i a : Fin 2) :
      (∑ x, witnessEndpointSampledTaylorBilinearRows D.shell k Γ τ α z m i a x *
        (jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) * ∏ l, F l (x l))) =
      ∑ p, ∑ y,
        (m p * (G p)⁻¹) * (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ) *
          row p i y * (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), phase l (z p l)) *
          (jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) *
            ∏ l, F l (witnessEndpointSampledTaylorBilinearPositions p i y l)) := by
    let term (u : (Fin 2 → Q[Γ]) × Q[Γ]) :=
      (m u.1 * (G u.1)⁻¹) * (jetMomentumCoordinate (rgIntegerDisplacement (z u.1 i)) a : ℂ) *
        row u.1 i u.2 * (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), phase l (z u.1 l))
    simpa only [Fintype.sum_prod_type, term, witnessEndpointSampledTaylorBilinearRows] using
      sum_grouped_positions (fun u => witnessEndpointSampledTaylorBilinearPositions u.1 i u.2)
        term (fun x => jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) * ∏ l, F l (x l))
  have hswap (f : Fin 2 → Fin 2 → (Fin 2 → Q[Γ]) → ℂ) :
      (∑ i, ∑ a, ∑ p, f i a p) = ∑ p, ∑ i, ∑ a, f i a p := by
    calc
      _ = ∑ i, ∑ p, ∑ a, f i a p :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp only [hgroup]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, hswap]
  apply Finset.sum_congr rfl
  intro p _
  have hfactor (i : Fin 2) :
      (∑ a : Fin 2, ∑ y,
        (m p * (G p)⁻¹) * (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ) *
          row p i y * (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), phase l (z p l)) *
          (jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) *
            ∏ l, F l (witnessEndpointSampledTaylorBilinearPositions p i y l))) =
      m p * (G p)⁻¹ * dir p i *
        (∑ y, row p i y *
          (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), phase l (z p l)) *
          ∏ l, F l (witnessEndpointSampledTaylorBilinearPositions p i y l)) := by
    dsimp only [dir]
    simp only [directional_eq_sum_leg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
  have hpos0 (y : Q[Γ]) : witnessEndpointSampledTaylorBilinearPositions p 0 y 0 = y ∧
      witnessEndpointSampledTaylorBilinearPositions p 0 y 1 = p 1 := by
    simp [witnessEndpointSampledTaylorBilinearPositions]
  have hpos1 (y : Q[Γ]) : witnessEndpointSampledTaylorBilinearPositions p 1 y 0 = 0 ∧
      witnessEndpointSampledTaylorBilinearPositions p 1 y 1 = y := by
    simp [witnessEndpointSampledTaylorBilinearPositions]
  have hfilter0 : (Finset.univ : Finset (Fin 2)).filter (fun l => (0 : Fin 2).val < l.val) = {1} := by
    decide
  have hfilter1 : (Finset.univ : Finset (Fin 2)).filter (fun l => (1 : Fin 2).val < l.val) = ∅ := by
    decide
  have hp :
      (∑ i : Fin 2, ∑ a : Fin 2, ∑ y,
        (m p * (G p)⁻¹) * (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ) *
          row p i y * (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), phase l (z p l)) *
          (jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) *
            ∏ l, F l (witnessEndpointSampledTaylorBilinearPositions p i y l))) =
      m p * (G p)⁻¹ *
        ((dir p 0 * rem p 0) * (phase 1 (z p 1) * F 1 (p 1)) +
          F 0 0 * (dir p 1 * rem p 1)) := by
    conv_lhs => rw [Fin.sum_univ_two]
    rw [hfactor 0, hfactor 1]
    simp only [Fin.prod_univ_two, hfilter0, hfilter1,
      Finset.prod_singleton, Finset.prod_empty, (hpos0 _).1, (hpos0 _).2, (hpos1 _).1, (hpos1 _).2]
    have h₀ : (∑ y, row p 0 y * phase 1 (z p 1) * (F 0 y * F 1 (p 1))) =
        rem p 0 * (phase 1 (z p 1) * F 1 (p 1)) := by
      unfold rem
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    have h₁ : (∑ y, row p 1 y * 1 * (F 0 0 * F 1 y)) = F 0 0 * rem p 1 := by
      unfold rem
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h₀, h₁]
    ring
  rw [hp, ← hTaylor p 0, ← hTaylor p 1]
  have hg : G p = phase 0 (z p 0) * phase 1 (z p 1) := Fin.prod_univ_two _
  simp only [Fin.prod_univ_two]
  symm
  calc
    _ = m p * (G p)⁻¹ * (G p * (F 0 (p 0) * F 1 (p 1)) - F 0 0 * F 1 0) := by
      rw [hg]
      ring
    _ = _ := by
      rw [mul_sub]
      field_simp [hG p]

private theorem liftDiameter_le_twice_quotient
    (Γ : AddSubgroup (ℤ × ℤ)) (p : Fin 2 → Q[Γ]) (z : Fin 2 → ℤ × ℤ)
    (hz : ∀ i, ‖rgIntegerDisplacement (z i)‖ = finiteVolumeJetDistance Γ (p i)) :
    (jetPositionDiameter (Fin.cons 0 z : Fin 3 → ℤ × ℤ) : ℝ) ≤ 2 * finiteVolumeJetDiameter Γ (Fin.cons 0 p) := by
  let := finiteVolumeJetPseudoMetric Γ
  let diameter := finiteVolumeJetDiameter Γ (Fin.cons 0 p)
  have hnonneg : 0 ≤ diameter := by
    unfold diameter finiteVolumeJetDiameter
    positivity
  have hp (i : Fin 2) : finiteVolumeJetDistance Γ (p i) ≤ diameter := by
    unfold diameter
    rw [finiteVolumeJetDiameter_eq_diam]
    have h := Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
      (show p i ∈ Set.range (Fin.cons 0 p) from ⟨i.succ, Fin.cons_succ _ _ _⟩)
      (show (0 : Q[Γ]) ∈ Set.range (Fin.cons 0 p) from ⟨0, Fin.cons_zero _ _⟩)
    change finiteVolumeJetDistance Γ (p i - 0) ≤ _ at h
    simpa only [sub_zero] using h
  have hz' (j : Fin 3) : ‖rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) j)‖ ≤ diameter := by
    refine Fin.cases (motive := fun j => ‖rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) j)‖ ≤ diameter) ?_
      (fun i => ?_) j
    · have hzero : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
        simp [rgIntegerDisplacement]
      simpa only [Fin.cons_zero, hzero, norm_zero] using hnonneg
    · simpa only [Fin.cons_succ, hz] using hp i
  have hbound (ij : Fin 3 × Fin 3) :
      ‖rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.1 - (Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.2)‖ ≤ 2 * diameter := by
    rw [show rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.1 - (Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.2) =
      rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.1) - rgIntegerDisplacement ((Fin.cons 0 z : Fin 3 → ℤ × ℤ) ij.2) by
        ext <;> simp [rgIntegerDisplacement]]
    exact (norm_sub_le _ _).trans (by linarith [hz' ij.1, hz' ij.2])
  let bound : NNReal := ⟨2 * diameter, mul_nonneg (by norm_num) hnonneg⟩
  change (jetPositionDiameter (Fin.cons 0 z) : ℝ) ≤ (bound : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold jetPositionDiameter
  apply Finset.sup_le
  intro ij _
  exact hbound ij

private theorem sampledTaylorBilinearRows_grouped_mass_le
    {I G : Type*} [Fintype I] [Fintype G] (p : I → G) (c : I → ℂ) (W : G → ℝ≥0∞) :
    (∑ x, W x * ‖∑ j, if p j = x then c j else 0‖ₑ) ≤ ∑ j, W (p j) * ‖c j‖ₑ := by
  classical
  calc
    _ ≤ ∑ x, (∑ j, if p j = x then ‖c j‖ₑ else 0) * W x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_comm (W x)]
      apply mul_le_mul_left
      simpa only [apply_ite (fun c : ℂ => ‖c‖ₑ), enorm_zero] using
        enorm_sum_le Finset.univ (fun j => if p j = x then c j else 0)
    _ = _ := by
      rw [sum_grouped_positions]
      simp only [mul_comm]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The absolute mass of each complete signed
derivative row is at most a fixed multiple of the incoming first
spatial moment. The norm uses the quotient diameter on both sides.
The derivative contributes its shell scale `s`. The constant is
chosen before the shell, twist, torus, labels and insertion. -/
theorem witnessEndpoint_sampledTaylorBilinearRows_mass_le [JetSamplingKernel] :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w y, ‖τ w y‖ = 1) →
      ∀ (α : Fin 2 → Fin 4) (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ),
        (∀ p i, (z p i : Q[Γ]) = p i) →
        (∀ p i, ‖rgIntegerDisplacement (z p i)‖ = finiteVolumeJetDistance Γ (p i)) →
      ∀ (m : (Fin 2 → Q[Γ]) → ℂ) (i a : Fin 2),
      let s := infraredScale D k
      let W (κ' : ℝ) (p : Fin 2 → Q[Γ]) :=
        ENNReal.ofReal (Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 p))))
      (∑ p, (ENNReal.ofReal s * W (κ / 2) p) *
        ‖witnessEndpointSampledTaylorBilinearRows D k Γ τ α z m i a p‖ₑ) ≤
        ENNReal.ofReal B * ∑ p, (ENNReal.ofReal (s * finiteVolumeJetDistance Γ (p i)) *
          W κ p) * ‖m p‖ₑ := by
  obtain ⟨B, c, hB, hc, hrow⟩ := witnessEndpoint_sampledBilinearTaylorQuotientRow_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro D k hvalid κ hκ hκc Γ _ τ hτ α z hzproj hz m i a s W
  let out (p : Fin 2 → Q[Γ]) (y : Q[Γ]) := witnessEndpointSampledTaylorBilinearPositions p i y
  let g (p : Fin 2 → Q[Γ]) (j : Fin 2) := witnessEndpointSampledLiftGauge τ (α j) (z p j)
  let sample (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :=
    witnessEndpointSampledTaylorQuotientRow D k Γ τ (α i) (z p i) y
  let coeff (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :=
    (m p * (∏ j, g p j)⁻¹) * (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ) *
      sample p y * (∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i.val < j.val), g p j)
  have hnormProd (p : Fin 2 → Q[Γ]) (S : Finset (Fin 2)) : ‖∏ j ∈ S, g p j‖ = 1 := by
    simp only [norm_prod, g, norm_liftGauge τ hτ, Finset.prod_const_one]
  have hcoeff (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :
      ‖coeff p y‖ₑ = ‖m p‖ₑ * ‖(jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ)‖ₑ *
        ‖sample p y‖ₑ := by
    have hg₁ : ‖(∏ j, g p j)⁻¹‖ₑ = 1 := by rw [← ofReal_norm, norm_inv, hnormProd, inv_one, ENNReal.ofReal_one]
    have hg₂ : ‖∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i.val < j.val), g p j‖ₑ = 1 := by
      rw [← ofReal_norm, hnormProd, ENNReal.ofReal_one]
    simp only [coeff, enorm_mul, hg₁, hg₂, mul_one]
  have hcoord (p : Fin 2 → Q[Γ]) :
      ‖(jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ)‖ₑ ≤
        ENNReal.ofReal ‖rgIntegerDisplacement (z p i)‖ := by
    rw [← ofReal_norm, Complex.norm_real, Prod.norm_def]
    apply ENNReal.ofReal_le_ofReal
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hplanar (p : Fin 2 → Q[Γ]) :
      jetPositionWeight (κ / 2) s (Fin.cons 0 (z p)) ≤
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 p))) := by
    have hdiam := liftDiameter_le_twice_quotient Γ p (z p) (hz p)
    refine Real.exp_le_exp.mpr ?_
    have hn : 0 ≤ finiteVolumeJetDiameter Γ (Fin.cons 0 p) := by
      unfold finiteVolumeJetDiameter
      positivity
    have hsq : Real.sqrt (s * jetPositionDiameter (Fin.cons 0 (z p))) ≤
        2 * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 p)) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hs hn)]
      have h := mul_le_mul_of_nonneg_left hdiam hs
      nlinarith only [h, mul_nonneg hs hn]
    have h := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h]
  have hout (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :
      out p y = witnessEndpointSampledTaylorBilinearPositions
        (fun l => (z p l : Q[Γ])) i y := by
    rw [show (fun l => (z p l : Q[Γ])) = p from funext (hzproj p)]
  have hmass (p : Fin 2 → Q[Γ]) :
      (∑ y, (ENNReal.ofReal s * W (κ / 2) (out p y)) * ‖coeff p y‖ₑ) ≤
        ENNReal.ofReal B * ((ENNReal.ofReal (s * finiteVolumeJetDistance Γ (p i)) * W κ p) *
          ‖m p‖ₑ) := by
    let d := ‖rgIntegerDisplacement (z p i)‖
    have hsam := hrow D k hvalid (κ / 2) (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2))
      ((half_le_self hκ).trans hκc) Γ τ hτ (α i) (z p) i
    change (∑ y, ENNReal.ofReal (s * d) *
      (W (κ / 2) (witnessEndpointSampledTaylorBilinearPositions
        (fun l => (z p l : Q[Γ])) i y) * ‖sample p y‖ₑ)) ≤
      ENNReal.ofReal (B * (s * d) * jetPositionWeight (κ / 2) s (Fin.cons 0 (z p))) at hsam
    calc
      _ ≤ (∑ y, ENNReal.ofReal (s * d) * (W (κ / 2) (out p y) * ‖sample p y‖ₑ)) * ‖m p‖ₑ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro y _
        rw [hcoeff, ENNReal.ofReal_mul hs]
        calc
          _ ≤ ENNReal.ofReal s * W (κ / 2) (out p y) *
              (‖m p‖ₑ * ENNReal.ofReal d * ‖sample p y‖ₑ) := by
            gcongr
            exact hcoord p
          _ = _ := by ac_rfl
      _ ≤ ENNReal.ofReal (B * (s * d) * jetPositionWeight (κ / 2) s (Fin.cons 0 (z p))) *
          ‖m p‖ₑ := by
        simp_rw [hout]
        exact mul_le_mul_left hsam _
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hB.le (mul_nonneg hs (norm_nonneg _))),
          ENNReal.ofReal_mul hB.le, hz]
        simp only [W, mul_assoc]
        gcongr
        exact hplanar p
  have hgroup := sampledTaylorBilinearRows_grouped_mass_le
    (fun u : (Fin 2 → Q[Γ]) × Q[Γ] => out u.1 u.2)
    (fun u => coeff u.1 u.2) (fun p => ENNReal.ofReal s * W (κ / 2) p)
  refine (by simpa only [Fintype.sum_prod_type, witnessEndpointSampledTaylorBilinearRows, out, coeff, g, sample] using hgroup :
    (∑ p, (ENNReal.ofReal s * W (κ / 2) p) *
      ‖witnessEndpointSampledTaylorBilinearRows D k Γ τ α z m i a p‖ₑ) ≤
      ∑ p, ∑ y, (ENNReal.ofReal s * W (κ / 2) (out p y)) * ‖coeff p y‖ₑ).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => hmass p

end TiltedIsing.Impl.Transfer
