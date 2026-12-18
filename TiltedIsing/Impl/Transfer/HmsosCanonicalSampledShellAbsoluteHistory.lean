-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteRows
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceRows
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Absolute lift sums for the signed sampled shell histories -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def shellOccurrenceLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (x : Fin N → Q[Γ]) (B : (i : Fin r) → (Fin (a.words i).length → ℤ × ℤ) → Prop) :
    {z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      (∀ i, B i (fun j => z ((a.words i).get j)))} ≃
      ((i : Fin r) → {z : Fin (a.words i).length → ℤ × ℤ //
        (∀ j, (z j : Q[Γ]) = x ((a.words i).get j)) ∧ B i z}) where
  toFun z i := ⟨fun j => z.val ((a.words i).get j), fun j => z.property.1 _, z.property.2 i⟩
  invFun y := ⟨(jetKernelOneStepWordEquiv a (ℤ × ℤ)).symm (fun i => (y i).val), by
    constructor
    · intro j
      exact ((y (a.wordSlotsEquiv.symm j).1).property.1 (a.wordSlotsEquiv.symm j).2).trans
        (congrArg x (a.wordSlotsEquiv.apply_symm_apply j))
    · intro i
      change B i (jetKernelOneStepWordEquiv a (ℤ × ℤ)
        ((jetKernelOneStepWordEquiv a (ℤ × ℤ)).symm (fun j => (y j).val)) i)
      rw [Equiv.apply_symm_apply]
      exact (y i).property.2⟩
  left_inv z := Subtype.ext ((jetKernelOneStepWordEquiv a (ℤ × ℤ)).symm_apply_apply z.val)
  right_inv y := funext fun i => Subtype.ext (congrFun
    ((jetKernelOneStepWordEquiv a (ℤ × ℤ)).apply_symm_apply (fun j => (y j).val)) i)

/-- Expand the product of the signed input coefficients over a common
occurrence fibre. An ordinary child can restrict its anchor to one
lift, while a source-bearing child sums over all absolute lifts. The
common factor can be the exact torus BBF channel with its orientation
sign and connected-expansion normalization (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_inputLiftProduct_hasSum
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (K : (i : Fin r) → (Fin (a.words i).length → L) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (α : Fin N → L) (x : Fin N → Q[Γ]) (coeff : ℂ)
    (B : (i : Fin r) → (Fin (a.words i).length → ℤ × ℤ) → Prop) (U : Fin r → ℂ) :
    let Y (i : Fin r) := {z : Fin (a.words i).length → ℤ × ℤ //
      (∀ j, (z j : Q[Γ]) = x ((a.words i).get j)) ∧ B i z}
    let F (i : Fin r) (z : Y i) := K i (fun j => α ((a.words i).get j)) z.val
    (∀ i, Summable (fun z => ‖F i z‖)) → (∀ i, HasSum (F i) (U i)) →
    let row (z : {z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      (∀ i, B i (fun j => z ((a.words i).get j)))}) :=
      coeff * jetKernelOneStepInputProduct a K (fun j => (α j, z.val j))
    Summable (fun z => ‖row z‖) ∧ HasSum row (coeff * ∏ i, U i) := by
  intro Y F hF hU row
  let e := shellOccurrenceLiftEquiv Γ a x B
  have hnorm (z : {z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      (∀ i, B i (fun j => z ((a.words i).get j)))}) :
      ‖row z‖ = ‖coeff‖ * ∏ i, ‖F i (e z i)‖ := by
    simp only [row, jetKernelOneStepInputProduct, norm_mul, norm_prod, F]
    rfl
  have hnormProduct : Summable (fun z : (i : Fin r) → Y i => ∏ i, ‖F i (z i)‖) :=
    (jetKernelOneStep_fintype_product_rows (fun i z => ‖F i z‖)
      (fun i => ∑' z, ‖F i z‖) (fun _ _ => norm_nonneg _) hF (fun _ => le_rfl)).1
  refine ⟨?_, ?_⟩
  · simp_rw [hnorm]
    exact (hnormProduct.comp_injective e.injective).mul_left ‖coeff‖
  · let product (z : (i : Fin r) → Y i) := coeff * ∏ i, F i (z i)
    have hprod : HasSum (fun z : (i : Fin r) → Y i => ∏ i, F i (z i)) (∏ i, U i) :=
      jetWick_split_product_hasSum F U hF hU
    have hscaled : HasSum product (coeff * ∏ i, U i) := hprod.mul_left coeff
    have hrow : row = product ∘ e := rfl
    rw [hrow]
    exact e.hasSum_iff.mpr hscaled

private def shellAbsolutePivotEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → Q[Γ]) (pivot : Fin n)
    (b : ℤ × ℤ) (hb : (b : Q[Γ]) = x pivot) :
    {z : Fin n → ℤ × ℤ // z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot} ≃
      {z : Fin n → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b} where
  toFun z := ⟨fun j => z.val j + b, fun j => by
    rw [QuotientAddGroup.mk_add, z.property.2, hb, sub_add_cancel], by
    change z.val pivot + b = b
    rw [z.property.1, zero_add]⟩
  invFun z := ⟨fun j => z.val j - b, by
    change z.val pivot - b = 0
    rw [z.property.2, sub_self], fun j => by
    rw [QuotientAddGroup.mk_sub, z.property.1, hb]⟩
  left_inv z := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)
  right_inv z := Subtype.ext (funext fun _ => sub_add_cancel _ _)

set_option backward.isDefEq.respectTransparency false in
/-- For an ordinary endpoint the same signed quotient coefficient can be
read with its selected pivot at any one representative of the pivot
class. The bulk gauge makes the endpoint coefficient invariant under
that common translation. This lets ordinary endpoints share an
absolute lift chart with source-bearing endpoints (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_ordinaryInput_hasSum_at_absolutePivot
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → Q[Γ]) (pivot : Fin (d.family.words i).length)
    (b : ℤ × ℤ) (hb : (b : Q[Γ]) = x pivot) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let Y := {z : Fin (d.family.words i).length → ℤ × ℤ //
      (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b}
    let f (z : Y) := d.liftedInput V τ ρ s i α z.val
    Summable (fun z => ‖f z‖) ∧ HasSum f (d.quotientInput Γ τ κ s u i α x) := by
  intro τ χ phase hphase u Y f
  let e := shellAbsolutePivotEquiv Γ x pivot b hb
  have ht (z : {z : Fin (d.family.words i).length → ℤ × ℤ //
      z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot}) :
      f (e z) = d.liftedInput V τ ρ s i α z.val :=
    d.liftedInput_translate V θ ρ s i α z.val b
  obtain ⟨hS, hsum⟩ :=
    d.quotientInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV i α x pivot hphase
  exact ⟨e.summable_iff.mp (hS.congr (fun z => congrArg norm (ht z).symm)),
    e.hasSum_iff.mp (hsum.congr_fun ht)⟩

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed selected history, ordinary children use one representative
of their quotient anchor, while source-bearing children use every
absolute anchor lift. Both kinds of input retain the same torus
residual, tree product and signed history coefficient. The source
positions in a marked endpoint are held fixed (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_mixedTorusHistory_hasSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (S : Fin (r + 1) → SourceRGRawKernel)
    (pins : Finset (Fin (r + 1))) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (x : Fin (d.pairs + d.pairs + d.external) → Q[Γ]) (coeff : ℂ)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((d.family.words i).get (pivot i))) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let marked := hmsosSampledShell_sourceEndpoint d S τ ρ s
    let αᵢ (i : Fin (r + 1)) (j : Fin (d.family.words i).length) := α ((d.family.words i).get j)
    let xᵢ (i : Fin (r + 1)) (j : Fin (d.family.words i).length) := x ((d.family.words i).get j)
    (∀ i ∈ pins, Summable (fun z => ‖marked i (αᵢ i) z‖)) →
    let K := fun i => if i ∈ pins then marked i else d.liftedInput V τ ρ s i
    let U := fun i => if i ∈ pins then
      hmsosSampledShell_absolutePeriodization Γ (marked i (αᵢ i)) (xᵢ i)
      else d.quotientInput Γ τ κ s u i (αᵢ i) (xᵢ i)
    let M := jetKernelOneStepCovariance J (fun i => (α (Fin.castAdd d.external i),
      x (Fin.castAdd d.external i)))
    let c := coeff * renormalizedVertexBBFChannel d.family M h.1.val h.2.val
    let row (z : {z : Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ //
      (∀ j, (z j : Q[Γ]) = x j) ∧ ∀ i ∉ pins, z ((d.family.words i).get (pivot i)) = b i}) :=
      c * jetKernelOneStepInputProduct d.family K (fun j => (α j, z.val j))
    Summable (fun z => ‖row z‖) ∧ HasSum row (c * ∏ i, U i) := by
  intro τ χ phase hphase u marked αᵢ xᵢ hmark K U M c row
  let B (i : Fin (r + 1)) (z : Fin (d.family.words i).length → ℤ × ℤ) :=
    i ∉ pins → z (pivot i) = b i
  let Y (i : Fin (r + 1)) := {z : Fin (d.family.words i).length → ℤ × ℤ //
    (∀ j, (z j : Q[Γ]) = xᵢ i j) ∧ B i z}
  let F (i : Fin (r + 1)) (z : Y i) := K i (αᵢ i) z.val
  have hF (i : Fin (r + 1)) : Summable (fun z => ‖F i z‖) ∧ HasSum (F i) (U i) := by
    by_cases hi : i ∈ pins
    · let e := Equiv.subtypeEquivRight
        (p := fun z => ∀ j, (z j : Q[Γ]) = xᵢ i j)
        (q := fun z => (∀ j, (z j : Q[Γ]) = xᵢ i j) ∧ B i z)
        (fun _ => ⟨fun hy => ⟨hy, fun hn => (hn hi).elim⟩, And.left⟩)
      let f (z : {z // ∀ j, (z j : Q[Γ]) = xᵢ i j}) := marked i (αᵢ i) z.val
      have hS : Summable (fun z => ‖f z‖) := (hmark i hi).comp_injective Subtype.val_injective
      have he : f = F i ∘ e := by
        funext z
        simp only [f, Function.comp_apply, F, K, ite_eq_left hi]
        rfl
      refine ⟨e.summable_iff.mp (hS.congr (fun z => congrArg norm (congrFun he z))), ?_⟩
      have hu : U i = ∑' z, f z := ite_eq_left hi
      rw [hu]
      exact e.hasSum_iff.mp (hS.of_norm.hasSum.congr_fun (congrFun he.symm))
    · let e := Equiv.subtypeEquivRight
        (p := fun z => (∀ j, (z j : Q[Γ]) = xᵢ i j) ∧ z (pivot i) = b i)
        (q := fun z => (∀ j, (z j : Q[Γ]) = xᵢ i j) ∧ B i z)
        (fun _ => ⟨fun hy => ⟨hy.1, fun _ => hy.2⟩, fun hy => ⟨hy.1, hy.2 hi⟩⟩)
      obtain ⟨hS, hsum⟩ := hmsosSampledShell_ordinaryInput_hasSum_at_absolutePivot d V Γ θ hθ
        κ ρ s hκ hρ hs hV i (αᵢ i) (xᵢ i) (pivot i) (b i) (hb i) hphase
      have he (z : {z // (∀ j, (z j : Q[Γ]) = xᵢ i j) ∧ z (pivot i) = b i}) :
          d.liftedInput V τ ρ s i (αᵢ i) z.val = F i (e z) := by
        simp only [F, K, ite_eq_right hi]
        rfl
      have hu : U i = d.quotientInput Γ τ κ s u i (αᵢ i) (xᵢ i) := ite_eq_right hi
      refine ⟨e.summable_iff.mp (hS.congr (fun z => congrArg norm (he z))), ?_⟩
      rw [hu]
      exact e.hasSum_iff.mp (hsum.congr_fun (fun z => (he z).symm))
  exact hmsosSampledShell_inputLiftProduct_hasSum Γ d.family K α x c B U
    (fun i => (hF i).1) (fun i => (hF i).2)

end TiltedIsing.Impl.Transfer

end
