-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaylorWickLimit

/-! # Exhaustion of the connected source scalar -/

@[expose] public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The connected vacuum colors, retaining the original arity index. -/
abbrev Item5VacuumColor := Σ s : ℕ, SourceRGVacuumColorDatum (s + 1)

namespace Item5VacuumColor

/-- The positive-source contribution of a selected vacuum color on the
same centered window as the finite scalar. -/
noncomputable def finiteCoefficient {D : KernelChart} {j : ℕ}
    (d : Item5VacuumColor) (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g : JetKernelOneStepPairingData D.p) (e : PosWord) : ℂ :=
  item5CenteredContraction d.2.family d.2.mask (F.internal (vacuumPairs d.2))
    (e.1 :: e.2) g.value (Item5CenteredState.selection D j)
    (fun f _ => V.component H Γ f)
    (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)

/-- The corresponding color of the production positive connected
scalar, with its sibling and ordered allocation factors. -/
noncomputable def productionCoefficient {p : Fin 2 → ℝ × ℝ}
    (d : Item5VacuumColor) (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : PosWord) : ℂ :=
  ((d.1 + 1).factorial : ℂ)⁻¹ *
    allocate (e.1 :: e.2) U (sourceRGVacuumContraction g (d.1 + 1) d.2)

/-- Sum the moving vacuum colors on the common cutoff. The production
series uses the original connected scalar and the same ordered word. -/
theorem tendsto_scalar_and_hasSum_of_colorLimits {D : KernelChart} {j : ℕ}
    (VF : Item5Cutoff → Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (g : JetKernelOneStepPairingData D.p)
    (U : SourceWord → Raw) (e : PosWord)
    (hcolor : ∀ d : Item5VacuumColor,
      Tendsto (fun F => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e)
        Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U e)))
    (B : Item5VacuumColor → ℝ) (hB : Summable B) (hB₀ : ∀ d, 0 ≤ B d)
    (hdom : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
      ∀ d ∈ (F.1.lattice j).vacuum, ‖finiteCoefficient d (VF F) H Γ (F.1.lattice j) g e‖ ≤ B d) :
    Tendsto (fun F => (VF F).scalar H Γ (F.1.lattice j) g e)
        Item5Cutoff.exhaustion (𝓝 (connectedScalar g U (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient g U e)
        (connectedScalar g U (e.1 :: e.2)) := by
  let exhaustionNeBot := Item5Cutoff.exhaustion_neBot
  let W (F : Item5Cutoff) := (F.1.lattice j).vacuum
  let a (F : Item5Cutoff) :=
    (↑(W F) : Set Item5VacuumColor).indicator
      (fun d => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e)
  let c (d : Item5VacuumColor) := d.productionCoefficient g U e
  have ha (d : Item5VacuumColor) : Tendsto (fun F => a F d) Item5Cutoff.exhaustion (𝓝 (c d)) :=
    (hcolor d).congr' ((tendsto_atTop.mp (Item5Cutoff.tendsto_vacuum j) {d}).mono fun F hF =>
      (Set.indicator_of_mem (show d ∈ (↑(W F) : Set _) from hF (Finset.mem_singleton_self d)) _).symm)
  have hb : ∀ᶠ F in Item5Cutoff.exhaustion, ∀ d, ‖a F d‖ ≤ B d := by
    filter_upwards [hdom] with F hF d
    by_cases hd : d ∈ W F
    · simpa only [a, Set.indicator_of_mem (show d ∈ (↑(W F) : Set _) from hd)] using hF d hd
    · simpa only [a, Set.indicator_of_notMem (show d ∉ (↑(W F) : Set _) from hd),
        norm_zero] using hB₀ d
  have hs : Summable c :=
    .of_norm_bounded hB fun d => le_of_tendsto (ha d).norm (hb.mono fun _ h => h d)
  have hprod : (∑' d, c d) = connectedScalar g U (e.1 :: e.2) := by
    rw [hs.tsum_sigma]
    simp only [c, productionCoefficient, connectedScalar, List.cons_ne_nil, false_and, ite_false]
  rw [← hprod]
  exact ⟨(tendsto_tsum_of_dominated_convergence hB ha hb).congr
    (fun F => (sum_eq_tsum_indicator (s := W F) (f := fun d =>
      finiteCoefficient d (VF F) H Γ (F.1.lattice j) g e)).symm), hs.hasSum⟩

private theorem alternating_vacuum {n : ℕ} (h : n = 0)
    (K : (Fin n → JetLeg) → (Fin n → Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    jetKernelOneStepAlternating K l x = K l x := by
  subst n
  rw [jetKernelOneStepAlternating, Fintype.sum_unique]
  have hp : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  simp only [hp, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  congr

/-- On Taylor shells and at shell zero, center-row domination identifies
the moving vacuum color with the original Gaussian production color. -/
theorem tendsto_finiteCoefficient_regular_of_dominated {D : KernelChart} {j : ℕ}
    (d : Item5VacuumColor) (VF : Item5Cutoff → Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (g : JetKernelOneStepPairingData D.p)
    (U : SourceWord → Raw) (e : PosWord) (hreg : D.loc = .taylor ∨ j = 0)
    (hinput : ∀ f k a y, Tendsto (fun F => (VF F).prepared H Γ f k a y) Item5Cutoff.exhaustion
      (𝓝 (U f k a y))) :
    let c := d.2
    let f : SourceWord := e.1 :: e.2
    let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
    let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
    ∀ (B : (Fin f.length → Fin (d.1 + 1)) → (Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt) → ℝ),
      (∀ owner, Summable (B owner)) → (∀ owner z, 0 ≤ B owner z) →
      (∀ owner, ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
        ∀ z ∈ (F.1.lattice j).internal (vacuumPairs c),
          ‖jetKernelOneStepInputProduct c.family
              (sourceRGRawMaskedInput c.family c.mask
                (fun i => (VF F).prepared H Γ (subword f owner i)))
                (jetKernelOneStepOccurrences z l x) *
            renormalizedVertexCumulant c.family (jetKernelOneStepCovariance g.value z)‖ ≤ B owner z) →
      Tendsto (fun F => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e)
        Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U e)) := by
  intro c f l x B hB hB₀ hdom
  let Z (F : Item5Cutoff) := (F.1.lattice j).internal (vacuumPairs c)
  let K (A : SourceWord → Raw) (owner : Fin f.length → Fin (d.1 + 1)) :=
    sourceRGRawMaskedInput c.family c.mask (fun i => A (subword f owner i))
  have hK (owner : Fin f.length → Fin (d.1 + 1)) (i : Fin (d.1 + 1)) (a y) :
      Tendsto (fun F => K ((VF F).prepared H Γ) owner i a y) Item5Cutoff.exhaustion
        (𝓝 (K U owner i a y)) := by
    simp only [K, sourceRGRawMaskedInput]
    split
    · exact hinput _ _ _ _
    · exact tendsto_const_nhds
  have hlim (owner : Fin f.length → Fin (d.1 + 1)) :=
    tendsto_finiteContraction_of_dominated c.family g.value Z
      (Item5Cutoff.tendsto_centers j (vacuumPairs c))
      (fun F => K ((VF F).prepared H Γ) owner) (K U owner) (hK owner) l x
      (B owner) (hB owner) (hB₀ owner) (hdom owner)
  let w (owner : Fin f.length → Fin (d.1 + 1)) :=
    (f.length.factorial : ℂ)⁻¹ * ((d.1 + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization c.family * (∏ i, ((subword f owner i).length.factorial : ℂ))
  have hsum := tendsto_finsetSum Finset.univ fun owner _ =>
    (tendsto_const_nhds (x := w owner)).mul (hlim owner)
  have hsplit : ¬ (D.loc = .sine ∧ j ≠ 0) := by
    rcases hreg with ht | h0
    · simp [ht]
    · simp [h0]
  have hF (F : Item5Cutoff) :
      d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e =
        ∑ owner, w owner * jetKernelOneStepFiniteContraction c.family g.value (Z F)
          (K ((VF F).prepared H Γ) owner) l x := by
    have heven (i : Fin (d.1 + 1)) : Even (c.family.words i).length := by
      rw [c.length]
      exact c.even i
    have hselection : Item5CenteredState.selection D j = fun _ => {.regular} := by
      funext f
      simp only [Item5CenteredState.selection, ← and_assoc, hsplit, false_and, ite_false]
    have hV (f : SourceWord) (i : Fin (d.1 + 1)) :
        (VF F).component H Γ f .regular = ⟨(VF F).prepared H Γ f, none⟩ := by
      simp only [Item5CenteredState.component, ← and_assoc, hsplit, false_and, ite_false]
    change item5CenteredContraction c.family c.mask (Z F) f g.value
      (Item5CenteredState.selection D j) (fun f _ => (VF F).component H Γ f) l x = _
    rw [hselection, regularContraction_eq_finite c.family heven c.mask (Z F) f g.value
      ((VF F).prepared H Γ) (fun f _ => (VF F).component H Γ f) hV l x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold w K
    ac_rfl
  have hprod :
      (∑ owner, w owner * jetKernelOneStepContraction c.family g.value (K U owner) l x) =
        d.productionCoefficient g U e := by
    change _ = ((d.1 + 1).factorial : ℂ)⁻¹ * allocate f U (sourceRGVacuumContraction g (d.1 + 1) c)
    simp only [allocate, sourceRGVacuumContraction, jetKernelOneStepAlternatingContraction,
      alternating_vacuum c.vacuum, jetKernelOneStepNormalizedContraction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold w K
    ac_rfl
  rw [← hprod]
  exact hsum.congr fun F => (hF F).symm

end Item5VacuumColor

end TiltedIsing.Impl.RG.Packet3
