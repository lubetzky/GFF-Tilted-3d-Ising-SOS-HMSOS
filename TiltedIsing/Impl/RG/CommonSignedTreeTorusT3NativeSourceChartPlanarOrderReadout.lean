-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSelfReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRetainedSelf
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPairlessRawSum
import Mathlib.Tactic

/-! # Joint convergence of the centered planar orders and the retained lifts -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal

-- The same injectivity argument as in HmsosSampledFiniteMixedRetainedSelf.
private theorem canonicalSelf_datum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  intro x y h
  obtain ⟨f, ⟨c, hc⟩, S, b⟩ := x
  obtain ⟨g, ⟨d, hd⟩, T, a⟩ := y
  have hfg : f = g := congrArg (fun D : JetKernelOneStepColorDatum 1 => D.degree 0) h
  subst g
  have hcd' : f - c = f - d :=
    congrArg (fun D : JetKernelOneStepColorDatum 1 => D.retained 0) h
  have hcd : c = d := by
    have h₁ := Finset.mem_range.mp hc
    have h₂ := Finset.mem_range.mp hd
    omega
  subst d
  let pack (D : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, Σ e : Fin 1 → ℕ, JetKernelOneStepSelections (fun i => f i + 2) e :=
    ⟨D.degree, D.retained, D.selection⟩
  have hOuter : (⟨fun _ => f - c, S⟩ :
      Σ e : Fin 1 → ℕ, JetKernelOneStepSelections (fun _ => f + 2) e) =
      ⟨fun _ => f - c, T⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp (congrArg pack h)).2
  have hS : S = T := eq_of_heq (Sigma.mk.inj_iff.mp hOuter).2
  subst T
  let colors (D : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, (i : Fin 1) → Fin (f i + 2) → Bool :=
    ⟨D.degree, D.color⟩
  have hb : b = a := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg colors h)).2)
  subst a
  rfl

private theorem sum_nonempty_unary_allocations (f : (Fin 1 → Bool) → ℂ) :
    (∑ a ∈ Finset.univ.erase (fun _ : Fin 1 => false), f a) = f (fun _ => true) := by
  classical
  apply Finset.sum_eq_single (fun _ => true)
  · intro a ha hne
    exfalso
    have ha₀ := (Finset.mem_erase.mp ha).1
    cases h : a 0
    · apply ha₀
      exact funext fun i => (congrArg a (Fin.eq_zero i)).trans h
    · apply hne
      exact funext fun i => (congrArg a (Fin.eq_zero i)).trans h
  · intro h
    have hne : (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
      intro he
      have h0 : true = false := congrFun he 0
      cases h0
    exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim

/-- The complete centered planar order sum including the literal unary carry
is absolutely convergent jointly with its ordered retained lifts. -/
theorem sourcedPlanarWord_order_summable_of_pinned_norm_and_ordinaryWickBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h₀ : input 0 = V.value) (R : NNReal) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let C := sourceRGShellPairing D g
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C input ρ s ζ R →
    Summable (fun p : Transfer.HmsosSampledShellPositionLifts Γ x × ℕ =>
      ‖(ζ⁻¹ ^ ((n + 2) / 2) * (∏ j, χ (α j) (p.1.val j))) *
        (Transfer.hmsosSampledShell_planarRawOrder C (sourceRGRawAdd V.value S)
          p.2 (n + 2) α p.1.val -
          Transfer.hmsosSampledShell_planarRawOrder C V.value p.2 (n + 2) α p.1.val)‖) := by
  classical
  intro s τ χ G C hV hS hPoint hReserve hSmall hWick
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Y := Transfer.HmsosSampledShellPositionLifts Γ x
  let z (v : Y) := ζ⁻¹ ^ ((n + 2) / 2) * (∏ j, χ (α j) (v.val j))
  let raw (r : ℕ) (v : Y) := z v *
    (Transfer.hmsosSampledShell_planarRawOrder C (sourceRGRawAdd V.value S) r (n + 2) α v.val -
     Transfer.hmsosSampledShell_planarRawOrder C V.value r (n + 2) α v.val)
  change Summable (fun p : Y × ℕ => ‖raw p.2 p.1‖)
  have hTail := sourcedPlanarWord_positiveOrder_summable_of_pinned_norm_and_ordinaryWickBudget
    Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S
    α x input h₀ R hV hS hPoint hReserve hSmall hWick
  apply sourceRG_summable_orderProd_of_zero_and_succ (fun v r => ‖raw r v‖)
    (fun _ _ => norm_nonneg _) _ hTail
  let row (v : Y) (d : JetKernelOneStepColorDatum 1) :=
    sourceRGRawColorContraction C 1 d (fun _ => S) (n + 2) α v.val
  let f (v : Y) (d : JetKernelOneStepCanonicalSelfIndex) := z v * row v d.datum
  have hColour := (sourcedPlanarWord_order_summable_of_pinned_norm Γ e hm D k g θ hθ
    κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S α x
    hV hS hPoint hReserve hSmall).1 0
  have hf : Summable (fun p : Y × JetKernelOneStepCanonicalSelfIndex => ‖f p.1 p.2‖) := by
    refine (hColour.comp_injective (Function.Injective.prodMap Function.injective_id
      canonicalSelf_datum_injective)).congr fun p => congrArg norm ?_
    dsimp only [Function.comp_apply, Prod.map, id_eq, Nat.zero_add, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul]
    rw [sum_nonempty_unary_allocations]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ite_true,
      f, row, z, χ, τ, C, mul_assoc]
  have hPhase (l : JetLeg) (y : ℤ × ℤ) : ‖χ l y‖ = 1 := by
    have ht : ∀ i, ‖τ i y‖ = 1 := fun i => finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ i y
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, ht, inv_one]
    · exact ht _
  have hCarry : Summable (fun v : Y => ‖z v * S (n + 2) α v.val‖) := by
    have h := planarSourcedJetRow_summable_of_norm_lt_top e (fun j => S (j + 2)) 2
      (κ + c) ρ s (add_nonneg hκ hc) hρ hs hS n α
    refine ((h.comp_injective Subtype.val_injective).mul_left ‖ζ⁻¹ ^ ((n + 2) / 2)‖).congr ?_
    intro v
    simp only [Function.comp_apply, z, norm_mul, norm_prod, hPhase, Finset.prod_const_one, mul_one]
  have hfibre (v : Y) := hf.prod_factor v
  have hSelf : Summable (fun v : Y => ‖∑' d, f v d‖) :=
    ((summable_prod_of_nonneg (fun p : Y × JetKernelOneStepCanonicalSelfIndex =>
      norm_nonneg (f p.1 p.2))).mp hf).2.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun v => norm_tsum_le_tsum_norm (hfibre v))
  refine (hCarry.add hSelf).of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
  have hz : z v ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hζ))
    (Finset.prod_ne_zero_iff.mpr (fun j _ => norm_ne_zero_iff.mp (by rw [hPhase]; exact one_ne_zero)))
  have hBulk := hWick.rawSelfColours_summable C input hρ hs hζ R (n + 2) α v.val
  rw [h₀] at hBulk
  have hRow := (summable_mul_left_iff hz).mp (hfibre v).of_norm
  have hEq := sourcedPlanarSelf_eq_carry_add_of_summable C (n + 2) V.value S α v.val (z v)
    hBulk hRow (fun d => by
      rw [d.datum.rawCentered_eq_allocations_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
        hκ hc hρ hcg hc₁ hcost hP hg V S (n + 2) α v.val hV hS hPoint (fun a y => by
          have h := hWick.rawFastRow_summable C input d.datum a y
          rwa [h₀] at h)]
      rw [sum_nonempty_unary_allocations]
      rfl)
  change ‖raw 0 v‖ ≤ _
  rw [show raw 0 v = _ from hEq]
  exact norm_add_le _ _

/-- The canonical unary indices cover all and only the colours with a
nonempty fast pairing, with no bound on incoming degree. -/
theorem canonicalSelf_datum_bijective :
    Function.Bijective (fun z : JetKernelOneStepCanonicalSelfIndex =>
      (⟨z.datum, z.pairs_pos⟩ : {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs})) := by
  refine ⟨fun _ _ h => canonicalSelf_datum_injective (congrArg Subtype.val h), ?_⟩
  intro z
  let cap := z.val.degree 0 + 2
  let n := z.val.external
  let e := Transfer.hmsosSampledShell_retainedColorDatumEquiv (Nat.succ_pos 0) cap n
  have hdeg (i : Fin 1) : z.val.degree i + 2 ≤ 2 * cap := by
    rw [Fin.eq_zero i]
    dsimp only [cap]
    omega
  let d : {d : JetKernelOneStepColorDatum 1 // (∀ i, d.degree i + 2 ≤ 2 * cap) ∧ d.external = n} :=
    ⟨z.val, hdeg, rfl⟩
  let u := e.symm d
  have hu : e u = d := e.apply_symm_apply d
  have hpos : 0 < (e u).val.pairs := by rw [hu]; exact z.property
  let v := Transfer.hmsosSampledShell_retainedSelfIndexEquiv cap n ⟨u, hpos⟩
  refine ⟨v.val, Subtype.ext ?_⟩
  exact (Transfer.hmsosSampledShell_retainedSelfIndexEquiv_datum cap n ⟨u, hpos⟩).trans
    (congrArg Subtype.val hu)

/-- In an even receiving word, the uncapped unary colour sum contributes
the alternating carry once alongside all canonical self-contractions. -/
theorem sourcedPlanarUnary_tsum_eq_alternating_carry_add_self_of_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (S : SourceRGRawKernel)
    (k : ℕ) (hk : Even (k + 2)) (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    let row (d : JetKernelOneStepColorDatum 1) :=
      sourceRGRawColorContraction G 1 d (fun _ => S) (k + 2) α x
    Summable row →
    (∑' d, row d) = jetKernelOneStepAlternating (S (k + 2)) α x +
      ∑' z : JetKernelOneStepCanonicalSelfIndex, row z.datum := by
  classical
  intro row hRow
  let D := JetKernelOneStepColorDatum 1
  let P : Set D := {d | ¬ 0 < d.pairs}
  let E : JetKernelOneStepCanonicalSelfIndex ≃ {d : D // 0 < d.pairs} :=
    Equiv.ofBijective _ canonicalSelf_datum_bijective
  have hsplit := hRow.tsum_subtype_add_tsum_subtype_compl P
  change (∑' d : P, row d.val) + (∑' d : (Pᶜ : Set D), row d.val) = _ at hsplit
  have hSelf : (∑' d : (Pᶜ : Set D), row d.val) = ∑' z : JetKernelOneStepCanonicalSelfIndex, row z.datum := by
    let e : {d : D // 0 < d.pairs} ≃ (Pᶜ : Set D) :=
      Equiv.subtypeEquivRight (fun d => by simp only [Set.mem_compl_iff, P, Set.mem_ofPred_eq, not_not])
    exact ((E.trans e).tsum_eq (fun d : (Pᶜ : Set D) => row d.val)).symm
  let cap := k + 2
  let e := Transfer.hmsosSampledShell_retainedColorDatumEquiv (Nat.succ_pos 0) cap (k + 2)
  let I := {i // ¬ 0 < (e i).val.pairs}
  let incl (i : I) : P := ⟨(e i.val).val, i.property⟩
  have hInj : Function.Injective incl := by
    intro a b h
    have hval := congrArg (fun z : P => z.val) h
    change (e a.val).val = (e b.val).val at hval
    exact Subtype.ext (e.injective (Subtype.ext hval))
  have hSupport : Function.support (fun d : P => row d.val) ⊆ Set.range incl := by
    intro d hd
    have hn : d.val.external = k + 2 := by
      by_contra hn
      apply hd
      unfold row sourceRGRawColorContraction sourceRGRawSector
      exact dite_eq_right (Ne.symm hn)
    have hdeg (i : Fin 1) : d.val.degree i + 2 ≤ 2 * cap := by
      have ht := d.val.total_degree
      simp only [Fin.sum_univ_one, Nat.eq_zero_of_not_pos d.property, zero_add] at ht
      rw [Fin.eq_zero i, ht, hn]
      dsimp only [cap]
      omega
    let t : {b : D // (∀ i, b.degree i + 2 ≤ 2 * cap) ∧ b.external = k + 2} := ⟨d.val, hdeg, hn⟩
    have he : e (e.symm t) = t := e.apply_symm_apply t
    have hp : ¬ 0 < (e (e.symm t)).val.pairs := by rw [he]; exact d.property
    refine ⟨⟨e.symm t, hp⟩, Subtype.ext ?_⟩
    change (e (e.symm t)).val = d.val
    rw [he]
  have hCarry : (∑' d : P, row d.val) = jetKernelOneStepAlternating (S (k + 2)) α x := by
    rw [← hInj.tsum_eq hSupport, tsum_fintype]
    exact Transfer.hmsosSampledShell_pairlessRawColorSum_eq_alternating G S cap k hk
      (by dsimp only [cap]; omega) α x
  rw [← hsplit, hCarry, hSelf]

end TiltedIsing.Impl.RG

end
