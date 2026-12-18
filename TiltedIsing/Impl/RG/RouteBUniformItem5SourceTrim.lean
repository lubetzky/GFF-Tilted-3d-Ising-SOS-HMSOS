-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumnSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumnSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumn
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearIndex
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # Uniform positive-source trim columns on physical Taylor charts -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress

/-- The shell gap pays the source-to-field Taylor moment in the
absolute singleton column. Both exterior permutations keep their
original half and the dimensionless gain is the ratio of scales. -/
theorem physical_bilinearProbe_columnMass_halfScale_le :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (k : ℕ),
      ∀ (s : ℝ), 0 < s → infraredScale D.shell k ≤ s / 2 →
      ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) (i a : Fin 2),
        let t := infraredScale D.shell k
        let u := anchor e
        (∑ π : Equiv.Perm (Fin 2), ∑' y : Pt,
          let o := bilinearSampleOutput u l x i a y
          let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
            Real.exp (κ * wickSpatialLength
              (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ) ≤
        ENNReal.ofReal (C * (t / s) * Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u))))) := by
  obtain ⟨cap, hcap, hsamp⟩ := @wickSpatialSample_mass_le coefficientRgReferenceSampler
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hsamp⟩ := hsamp κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro A D k s hs hgap e l x i a t u
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have horder : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> rfl
  let B (y : Pt) := ENNReal.ofReal (t * Real.exp (κ *
      wickSpatialLength (wickSpatialSites t (jetTaylorOutput (sourceBilinearAnchor x) i.succ y)))) *
      ‖@sourceBilinearRow D.sampler D.shell k x i a y‖ₑ
  have hterm (π : Equiv.Perm (Fin 2)) (y : Pt) :
      let o := bilinearSampleOutput u l x i a y
      let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
      ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ =
        ENNReal.ofReal (1 / 2) * B y := by
    dsimp only
    rw [bilinearProbe_sampleOutput, enorm_mul, enorm_mul]
    have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, mul_one, ← ofReal_norm, norm_inv, Complex.norm_ofNat,
      bilinearColumn_permute_sites]
    have hj (β : Fin 2 → JetLeg) : jetWordOrder (β ∘ π.symm) = jetWordOrder β :=
      Equiv.sum_comp π.symm (fun k => (β k).2.order)
    rw [hj]
    simp only [bilinearSampleOutput, jetWordOrder, sourceBilinearUnit_order, pow_one,
      bilinearColumn_joined_eq κ t ht, jetPositionWeight, sourceBilinearSample_anchor,
      ← wickSpatialLength_sites_eq_of_degree_le_four (by decide : 3 ≤ 4) t ht,
      B, one_div]
    ac_rfl
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_two, two_nsmul, ← add_mul]
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hhalf, one_mul, bilinearColumn_joined_eq κ s hs.le]
  have hKernel : coefficientRgReferenceSampler.kernel D.shell k = D.sampler.kernel D.shell k :=
    coefficientRgReferenceSampler_kernel (physicalNativeShellChart A) k
  have hv := hsamp D.shell k (coefficientRgReferenceSampler_valid (physicalNativeShellChart A) k)
    s hs hgap 2 (by decide) (sourceBilinearAnchor x) i.succ
    (JetMultiIndex.unit a)
  simpa only [B, sourceBilinearRow, jetTaylorSampling, hKernel, sourceBilinearAnchor, Fin.cases_succ, horder, pow_one,
    Nat.factorial_one, Nat.cast_one, mul_one, wickSpatialLength_sites_eq_of_degree_le_four
      (by decide : 3 ≤ 4) s hs.le, jetPositionWeight] using hv

end TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5BilinearForwardIx

/-- The four sample directions have the same shell-gap bound. The
derivative carry contributes at most one in complete input units. -/
theorem physical_tsum_mass_le :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧ ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ j,
      ∀ (b s : ℝ), 0 < b → 0 < s → infraredScale D.shell (j + 1) ≤ s / 2 →
      ∀ (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt),
        let t := infraredScale D.shell (j + 1)
        (∑' c, mass c D j e l x κ b t) ≤
          ENNReal.ofReal (1 + 4 * C * (t / s)) *
            (Item5RelativeSourceSlot.bilinear e l x).weight κ b s t 0 := by
  obtain ⟨cap, hcap, hsample⟩ := Item5SourceTrimAddress.physical_bilinearProbe_columnMass_halfScale_le
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro A D j b s hb hs hgap e l x t
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  let I := (Item5RelativeSourceSlot.bilinear e l x).weight κ b s t 0
  let M (π : Equiv.Perm (Fin 2)) (c : Unit ⊕ (Fin 2 × Fin 2 × Pt)) :=
    mass (π, c) D j e l x κ b t
  have hder : (∑ π : Equiv.Perm (Fin 2), M π (.inl ())) ≤ I := by
    have hp (π : Equiv.Perm (Fin 2)) : M π (.inl ()) ≤ ENNReal.ofReal (1 / 2) * I := by
      have hb' : accepts (π, .inl ()) l := trivial
      simpa only [M, mass, hb', ite_true, I] using derivative_weight_le D j e l x π
        hκ.le hb ht (hgap.trans (by linarith))
    refine (Finset.sum_le_sum fun π _ => hp π).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_two, two_nsmul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsam (i a : Fin 2) :
      (∑ π : Equiv.Perm (Fin 2), ∑' y : Pt, M π (.inr (i, a, y))) ≤
        ENNReal.ofReal (C * (t / s)) * I := by
    by_cases hz : ∀ i, (l i).2 = JetMultiIndex.zero
    · have horder : jetWordOrder l = 0 := by simp [jetWordOrder, hz, JetMultiIndex.order, JetMultiIndex.zero]
      have hweight (π : Equiv.Perm (Fin 2)) (y : Pt) :
          let o := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ l) x i a y
          let p := Item5SourceTrimAddress.bilinearProbe D (j + 1) (e.val 0)
            (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          M π (.inr (i, a, y)) =
            ENNReal.ofReal (b ^ 2 / 2) *
              (ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
                Real.exp (κ * wickSpatialLength (wickSpatialSites t
                  (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => 0))))) * ‖p.weight‖ₑ) := by
        intro o p
        have ha : accepts (π, .inr (i, a, y)) l := hz
        rw [show M π (.inr (i, a, y)) = mass (π, .inr (i, a, y)) D j e l x κ b t from rfl,
          mass, ite_eq_left ha]
        change (Item5RelativeSourceSlot.bilinear e (o.1 ∘ π.symm) (o.2 ∘ π.symm)).weight κ b t t 0 *
          ‖((Item5RelativeSourceSlot.bilinear e (o.1 ∘ π.symm) (o.2 ∘ π.symm)).relativeTrimProbe
            D j (.inr (π, .inr (x, i, a, y)))).weight‖ₑ = _
        rw [Item5RelativeSourceSlot.relativeTrimProbe_bilinear,
          Item5RelativeSourceSlot.weight_bilinear_zero e _ _ κ b t t hb ht, mul_assoc]
      simp_rw [hweight, ENNReal.tsum_mul_left, ← Finset.mul_sum]
      have h := hsample A (j + 1) s hs hgap (e.val 0) (Prod.fst ∘ l) x i a
      simp only [e.property, add_zero] at h
      refine (mul_le_mul_right h _).trans_eq ?_
      dsimp only [I]
      rw [Item5RelativeSourceSlot.weight_bilinear_zero e l x κ b s t hb ht, horder, pow_zero,
        one_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ C * (t / s))]
      ac_rfl
    · have hm (π : Equiv.Perm (Fin 2)) (y : Pt) : M π (.inr (i, a, y)) = 0 := by
        have hna : ¬ accepts (π, .inr (i, a, y)) l := by
          exact hz
        simp only [M, mass, ite_eq_right hna]
      simp only [hm, tsum_zero, Finset.sum_const_zero, zero_le]
  have hsplit (π : Equiv.Perm (Fin 2)) :
      (∑' c, M π c) = M π (.inl ()) + ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c) := by
    rw [Summable.tsum_sum (f := M π) ENNReal.summable ENNReal.summable, tsum_fintype]
    simp only [Fintype.sum_unique]
  have hperm :
      (∑ π : Equiv.Perm (Fin 2), ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c)) =
        ∑ i : Fin 2, ∑ a : Fin 2, ∑ π : Equiv.Perm (Fin 2), ∑' y : Pt, M π (.inr (i, a, y)) := by
    have hp (π : Equiv.Perm (Fin 2)) :
        (∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c)) =
          ∑ i : Fin 2, ∑ a : Fin 2, ∑' y : Pt, M π (.inr (i, a, y)) := by
      rw [ENNReal.tsum_prod' (f := fun p : Fin 2 × Fin 2 × Pt => M π (.inr p)), tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.tsum_prod' (f := fun p : Fin 2 × Pt => M π (.inr (i, p))), tsum_fintype]
    simp_rw [hp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  let B := ENNReal.ofReal (C * (t / s))
  have hB : (∑ i : Fin 2, ∑ a : Fin 2, B * I) = ENNReal.ofReal (4 * C * (t / s)) * I := by
    simp only [Fin.sum_univ_two, ← add_mul]
    congr 1
    dsimp only [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ = (∑ π : Equiv.Perm (Fin 2), M π (.inl ())) +
        ∑ π : Equiv.Perm (Fin 2), ∑' c : Fin 2 × Fin 2 × Pt, M π (.inr c) := by
      rw [ENNReal.tsum_prod (f := M), tsum_fintype (f := fun π : Equiv.Perm (Fin 2) => ∑' c, M π c)]
      simp_rw [hsplit, Finset.sum_add_distrib]
    _ ≤ I + ∑ i : Fin 2, ∑ a : Fin 2, B * I := by
      rw [hperm]
      exact add_le_add hder (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hsam i a)
    _ = _ := by
      rw [hB]
      calc
        _ = (ENNReal.ofReal 1 + ENNReal.ofReal (4 * C * (t / s))) * I := by
          rw [add_mul, ENNReal.ofReal_one, one_mul]
        _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]

end Item5BilinearForwardIx

namespace Item5PositiveTrimColumn

/-- The full trim at every positive order has an anchor- and
cutoff-uniform column mass bound. The only nonidentity fibre is the
singleton bilinear, for which the half-scale gap pays the Taylor
moment before the positive sum. -/
theorem physical_tsum_weight_le :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ j,
      ∀ (b s : ℝ), 0 < b → 0 < s → infraredScale D.shell (j + 1) ≤ s / 2 →
      ∀ (m : ℕ) (Z : Item5SamplingWindow) (r : Item5RelativeSourceSlot m),
        (∑' c : {c : Item5PositiveTrimColumn m Z // c.input D j = r},
          c.val.weight D j κ b s (infraredScale D.shell (j + 1))) ≤ K := by
  obtain ⟨κ₀, hκ₀, hmass⟩ := Item5BilinearForwardIx.physical_tsum_mass_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hmass⟩ := hmass κ hκ hk
  let K := ENNReal.ofReal (1 + 2 * C)
  have hK : 1 ≤ K := by
    simpa only [ENNReal.ofReal_one, K] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + 2 * C by linarith))
  refine ⟨K, ENNReal.ofReal_ne_top, hK, ?_⟩
  intro A D j b s hb hs hgap m Z r
  let t := infraredScale D.shell (j + 1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hts : t ≤ s := hgap.trans (by linarith)
  by_cases hsector : m ≠ 0 ∨ r.1 ≠ 0
  · exact (tsum_weight_le_of_identitySector D j r hsector hκ.le hb ht hts).trans hK
  · push_neg at hsector
    obtain ⟨rfl, hn⟩ := hsector
    rcases r with ⟨n, ⟨x, e⟩, l⟩
    change n = 0 at hn
    subst n
    let r := Item5RelativeSourceSlot.bilinear e l x
    let I := {c : Item5PositiveTrimColumn 0 Z // c.input D j = r}
    let W (c : I) := c.val.weight D j κ b s t
    let U : Set I := {c | (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0}
    let V := r.weight κ b s t 0
    have hU : Function.support W ⊆ U := by
      intro c hc
      change (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0
      intro he
      exact hc (by simp only [W, weight, he, enorm_zero, mul_zero, ENNReal.zero_div])
    let forward (c : U) :=
      c.val.val.toBilinearForward
    have hInject : Function.Injective forward := by
      intro c d he
      let lift (a : U) : {a : Item5PositiveTrimColumn 0 Z //
          a.input D j = r ∧ (a.1.relativeTrimProbe D j a.2.val).weight ≠ 0} :=
        ⟨a.val.val, a.val.property, a.property⟩
      have hf := toBilinearForward_injective_of_input (Z := Z) D j e l x
        (a₁ := lift c) (a₂ := lift d) he
      have he : c.val.val = d.val.val := congrArg (fun a => a.val) hf
      exact Subtype.ext (Subtype.ext he)
    have hforward (c : U) :
        W c.val = Item5BilinearForwardIx.mass (forward c) D j e l x κ b t / V := by
      let d := c.val.val
      have hinput : d.input D j = r := c.val.property
      have hnonzero : (d.1.relativeTrimProbe D j d.2.val).weight ≠ 0 := c.property
      have ha := d.forward_accepts_of_nonzero D j e l x hinput hnonzero
      have he := d.recover_bilinear_of_ne_zero D j e l x hinput hnonzero
      have hout := congrArg (fun p : Item5RelativeSourceSlot 0 × Item5SourceTrimAddress =>
        p.1.weight κ b t t 0 * ‖(p.1.relativeTrimProbe D j p.2).weight‖ₑ) he
      change d.1.weight κ b t t 0 * ‖(d.1.relativeTrimProbe D j d.2.val).weight‖ₑ /
        (d.input D j).weight κ b s t 0 = _
      rw [hinput, hout, Item5BilinearForwardIx.mass, ite_eq_left ha]
    change (∑' i : I, W i) ≤ K
    rw [← tsum_subtype_eq_of_support_subset hU]
    simp_rw [hforward]
    refine (ENNReal.tsum_comp_le_tsum_of_injective hInject (fun u =>
      Item5BilinearForwardIx.mass u D j e l x κ b t / V)).trans ?_
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (.inl (r.weight_ne_zero κ b s t hb ht 0))
      (.inl (r.weight_ne_top κ b s t 0))).mpr
    refine (hmass A j b s hb hs hgap e l x).trans (mul_le_mul' ?_ le_rfl)
    apply ENNReal.ofReal_le_ofReal
    have hhalf : t / s ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hhalf hC.le]

end Item5PositiveTrimColumn

end TiltedIsing.Impl.RG.Packet3
