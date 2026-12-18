-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedTree
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # The signed fixed-selection BBF difference on a pinned quotient word

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The endpoint and tree carrier comes from the
actual signed chart. Compatible residual images give the lifted bulk
block. Taking the difference keeps the residual block intact.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At fixed word, selection, and compatible contraction history, the
difference uses exactly the same normalized signed endpoint product
and lifted tree lines in both terms. The planar term is indexed by
the complete pinned word lifts. -/
theorem JetKernelOneStepColorDatum.quotientTree_sub_eq_liftSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (z : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Q[Γ] //
      (z ((d.family.words root).get (pivot root))).2 = 0})
    (base : {base : Fin (r + 1) → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((d.family.words i).get (pivot i))).2)
    (coeff : ℂ) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let α := fun i (j : Fin (d.family.words i).length) => (z.val ((d.family.words i).get j)).1
    let x := fun i (j : Fin (d.family.words i).length) => (z.val ((d.family.words i).get j)).2
    let Y := fun i => {y : Fin (d.family.words i).length → ℤ × ℤ //
      y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (pivot i)}
    let E := finiteVolumeBBFPinnedEndpointLiftEquiv Γ d.family root pivot z base hbase
    let C := fun (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) =>
      jetKernelOneStepCovariance (fun l m : JetLeg × (ℤ × ℤ) =>
        let v := l.2 - m.2
        τ (infraredLabelFlavor l.1.1) v *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0))
        (fun i => (E.symm (y, η)).val.val (Fin.castAdd d.external i))
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => z.val (Fin.castAdd d.external i))
    let I (M : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let L := fun y η => contractionCovarianceProduct (C y η) h.2.val
    let f := fun (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) =>
      coeff * jetKernelOneStepInputProduct d.family (d.liftedInput V τ ρ s) (E.symm (y, η)).val.val
    Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
      ‖f v.1 v.2 * (L v.1 v.2 * I (C v.1 v.2))‖) ∧
      Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
        ‖f v.1 v.2 * (L v.1 v.2 * (I J - I (C v.1 v.2)))‖) ∧
      coeff * (jetKernelOneStepInputProduct d.family (d.quotientInput Γ τ κ s u) z.val *
          (contractionCovarianceProduct J h.2.val * I J)) -
        (∑' y, ∑' η, f y η * (L y η * I (C y η))) =
        ∑' y, ∑' η, f y η * (L y η * (I J - I (C y η))) := by
  intro s τ χ phase hphase u α x Y E C J I L f
  let F := fun i (y : Y i) => d.liftedInput V τ ρ s i (α i) y.val
  have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖τ w v‖ = 1 := by
    rw [show τ w v = finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let U := fun i => d.quotientInput Γ τ κ s u i (α i) (x i)
  have hF (i) := d.quotientInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV
    i (α i) (x i) (pivot i) hphase
  let zeroAnchor : {η : Fin (r + 1) → Γ // η root = 0} := ⟨0, rfl⟩
  let Z := fun y => (E.symm (y, zeroAnchor)).val.val
  have hZ (y) (i) : ((Z y i).1, ((Z y i).2 : Q[Γ])) = z.val i :=
    congrFun (E.symm (y, zeroAnchor)).property i
  have hLift (y) (η : {η : Fin (r + 1) → Γ // η root = 0})
      (j : Fin (d.pairs + d.pairs + d.external)) :
      (E.symm (y, η)).val.val j = ((Z y j).1, (Z y j).2 + (η.val (d.family.owner j)).val) := by
    have hη := finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ
      (N := d.pairs + d.pairs + d.external) d.family root pivot z base hbase y η j
    have h₀ := finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ
      (N := d.pairs + d.pairs + d.external) d.family root pivot z base hbase y zeroAnchor j
    refine hη.trans ?_
    have hZ₀ : Z y j = ((z.val j).1, (y (d.family.owner j)).val (d.family.wordSlot j) +
        (base.val (d.family.owner j) + (zeroAnchor.val (d.family.owner j)).val)) := h₀
    rw [hZ₀]
    simp only [zeroAnchor, Pi.zero_apply, AddSubgroup.coe_zero, add_zero, add_assoc]
  have hh := sourceRGShellBounds_selectedTree_sub_eq_endpointLiftSum Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg hcost d.family h root z.val Z hZ F U (fun i => (hF i).1) (fun i => (hF i).2) coeff
  have hC (y) (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      C y η = jetKernelOneStepCovariance (fun l m : JetLeg × (ℤ × ℤ) =>
        let v := l.2 - m.2
        τ (infraredLabelFlavor l.1.1) v *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0))
        (fun i => ((Z y (Fin.castAdd d.external i)).1, (Z y (Fin.castAdd d.external i)).2 +
          (η.val (d.family.owner (Fin.castAdd d.external i))).val)) := by
    dsimp only [C]
    congr 1
    funext i
    exact hLift y η (Fin.castAdd d.external i)
  have hf (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      f y η = coeff * ∏ i, F i (y i) := by
    dsimp only [f, jetKernelOneStepInputProduct]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hz (j : Fin (d.family.words i).length) :
        (E.symm (y, η)).val.val ((d.family.words i).get j) =
          (α i j, (y i).val j + (base.val i + (η.val i).val)) := by
      have hv := finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ
        (N := d.pairs + d.pairs + d.external) d.family root pivot z base hbase
        y η ((d.family.words i).get j)
      refine hv.trans ?_
      have hp : (⟨d.family.owner ((d.family.words i).get j),
          d.family.wordSlot ((d.family.words i).get j)⟩ :
          Σ v : Fin (r + 1), Fin (d.family.words v).length) = ⟨i, j⟩ :=
        d.family.word_slots_bijective.1 (d.family.get_wordSlot ((d.family.words i).get j))
      exact congrArg (fun v : Σ v : Fin (r + 1), Fin (d.family.words v).length =>
        (α i j, (y v.1).val v.2 + (base.val v.1 + (η.val v.1).val))) hp
    simp_rw [hz]
    exact d.liftedInput_translate V θ ρ s i (α i) (y i).val (base.val i + (η.val i).val)
  simp only [hf, L, hC, I, J, jetKernelOneStepInputProduct,
    JetKernelOneStepColorDatum.external, JetKernelOneStepColorDatum.pairs]
  simpa only [U, α, x, s, F, JetKernelOneStepColorDatum.pairs, JetKernelOneStepColorDatum.external]
    using hh

/-- The finite quotient contraction is exactly the signed sum of
compatible channels, including the coefficient extraction on the
retained exterior monomial. -/
theorem jetKernelOneStepNormalizedContraction_eq_sum_channels
    {X : Type*} [Fintype X] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : L × X → L × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepNormalizedContraction a g K α x =
      ∑ z : Fin (q + q) → L × X,
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          jetKernelOneStepDatumNormalization a *
            (jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
              renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) h.1.val h.2.val) := by
  rw [jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, tsum_fintype,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
  simp only [Finset.mul_sum]
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro S hS
  exact Finset.sum_coe_sort _ _ |>.symm

/-- Sum the signed selected coefficient defects at a fixed order and
subtract the same bulk jets from both charts. -/
theorem finiteVolumeBBFCanonicalChart_localized_sub_eq_sum
    (Γ : AddSubgroup (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (torus bulk wind : ι → FiniteVolumeJetChart Γ) (correction : FiniteVolumeJetChart Γ)
    (h : ∀ i, torus i - bulk i = wind i) :
    (finiteVolumeBBFCanonicalChart Γ torus - correction) -
      (finiteVolumeBBFCanonicalChart Γ bulk - correction) = ∑ i, wind i := by
  rw [show ∀ a b c : FiniteVolumeJetChart Γ, (a - c) - (b - c) = a - b by intros; abel]
  unfold finiteVolumeBBFCanonicalChart
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

end TiltedIsing.Impl.RG
