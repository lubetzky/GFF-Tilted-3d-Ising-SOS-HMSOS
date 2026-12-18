-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5
public import TiltedIsing.Impl.RG.CommonSignedTreeSixLeg

import Mathlib.Logic.Equiv.Fin.Basic

/-! # Repeated ordered source occurrences in signed rows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- With two occurrences of the same edge on one child, the child's
Taylor factorial cancels the global inverse factorial. The row may
include an arbitrary signed Wick contraction. -/
theorem allocate_repeated_single (e : CoefficientRgEdge) (U : SourceWord → Raw)
    (row : (Fin 1 → Raw) → ℂ) :
    allocate [e, e] U row = row (fun _ => U [e, e]) := by
  classical
  have h (f : Fin ([e, e] : SourceWord).length → Fin 1) :
      f = fun _ => 0 := Subsingleton.elim _ _
  have hs (f : Fin ([e, e] : SourceWord).length → Fin 1) (i : Fin 1) :
      subword [e, e] f i = [e, e] := by
    rw [h f, Subsingleton.elim i 0]
    exact repeatedAllocation e
  simp [allocate, hs, Nat.factorial_two]

private noncomputable def orderedTaylorAllocation {r : ℕ} {K : Type*}
    (e : SourceWord) (U : SourceWord → K) (row : (Fin r → K) → ℂ) : ℂ :=
  (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin r,
    (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) * row (fun i => U (subword e f i))

/-- Four assignments survive for two labelled occurrences and two possible
children. The two split assignments have identical subwords at a repeated
edge and each carries (1/2!). The two same-child assignments each have
unit weight. The input row keeps its order and its Wick sign. -/
private theorem orderedTaylorAllocation_repeated_pair {K : Type*}
    (e : CoefficientRgEdge) (U : SourceWord → K) (row : (Fin 2 → K) → ℂ) :
    orderedTaylorAllocation [e, e] U row =
      row ![U [e, e], U []] + row ![U [], U [e, e]] + row ![U [e], U [e]] := by
  classical
  let F (f : Fin 2 → Fin 2) : ℂ :=
    (∏ i, (((subword [e, e] f i).length.factorial : ℕ) : ℂ)) *
      row (fun i => U (subword [e, e] f i))
  change ((2 : ℕ).factorial : ℂ)⁻¹ * (∑ f, F f) = _
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp F, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv, F]
  have subwords (a b : Fin 2) :
      (fun i => U (subword [e, e] ![a, b] i)) =
        ![U ((if a = 0 then [e] else []) ++ (if b = 0 then [e] else [])),
          U ((if a = 1 then [e] else []) ++ (if b = 1 then [e] else []))] := by
    funext i
    fin_cases i <;> simp [subword, List.ofFn_succ, List.filterMap_cons] <;>
      split_ifs <;> rfl
  change ((2 : ℕ).factorial : ℂ)⁻¹ *
    (((∏ i, (((subword [e, e] ![0, 0] i).length.factorial : ℕ) : ℂ)) *
        row (fun i => U (subword [e, e] ![0, 0] i)) +
      (∏ i, (((subword [e, e] ![0, 1] i).length.factorial : ℕ) : ℂ)) *
        row (fun i => U (subword [e, e] ![0, 1] i))) +
     ((∏ i, (((subword [e, e] ![1, 0] i).length.factorial : ℕ) : ℂ)) *
        row (fun i => U (subword [e, e] ![1, 0] i)) +
      (∏ i, (((subword [e, e] ![1, 1] i).length.factorial : ℕ) : ℂ)) *
        row (fun i => U (subword [e, e] ![1, 1] i)))) = _
  simp only [subwords, Fin.prod_univ_two]
  norm_num [subword, List.ofFn_succ, List.filterMap_cons, Nat.factorial_two]
  ring

/-- The same four assignments in the production source allocator. -/
theorem allocate_repeated_pair (e : CoefficientRgEdge) (U : SourceWord → Raw)
    (row : (Fin 2 → Raw) → ℂ) :
    allocate [e, e] U row =
      row ![U [e, e], U []] + row ![U [], U [e, e]] + row ![U [e], U [e]] :=
  orderedTaylorAllocation_repeated_pair e U row

/-- The repeated word on the actual marked color coefficient. The
outer field antisymmetrization and the complete BBF channel stay in
each summand. -/
theorem markedColor_repeated_pair (d : JetKernelOneStepColorDatum 2)
    (ix : ChannelIx d.family)
    (marks : Decorations 2 ix.1.val.toList.length (d.pairs - ix.1.val.toList.length))
    (g : ℂ → ℂ → (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : ℂ → ℂ → SourceWord → Raw) (e : CoefficientRgEdge)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let row (words : Fin 2 → SourceWord) :=
      decoratedRow d.family ix marks g
        (fun t u => sourceRGRawMaskedInput d.family d.mask (fun i => U t u (words i))) a x
    markedColor d ix marks g U [e, e] d.external a x =
      row ![[e, e], []] + row ![[], [e, e]] + row ![[e], [e]] := by
  intro row
  simp only [markedColor, sourceRGRawSector, JetKernelOneStepColorDatum.external, dite_true]
  exact orderedTaylorAllocation_repeated_pair e id row

/-- The two allocations in a field-free marked row use the same
coefficients. A positive source word avoids the separate pin used for
the extensive empty-word scalar. -/
theorem markedVacuum_repeated_pair (d : SourceRGVacuumColorDatum 2)
    (ix : ChannelIx d.family)
    (g : ℂ → ℂ → (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : ℂ → ℂ → SourceWord → Raw) (e : CoefficientRgEdge)
    (marks : Decorations 2 ix.1.val.toList.length
      (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j)))
          .fastBlack - ix.1.val.toList.length)) :
    let row (words : Fin 2 → SourceWord) :=
      decoratedRow d.family ix marks g
        (fun t u => sourceRGRawMaskedInput d.family d.mask (fun i => U t u (words i)))
        (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)
    markedVacuum d ix g U [e, e] marks =
      row ![[e, e], []] + row ![[], [e, e]] + row ![[e], [e]] := by
  intro row
  simp only [markedVacuum, List.cons_ne_nil, false_and, ite_false]
  exact orderedTaylorAllocation_repeated_pair e id row

/-- Both allocations preserve the negative off-diagonal cofactor sign.
The split term is the product of the first Taylor coefficients with
coefficient one, after adding both labelled assignments. -/
theorem allocate_repeated_signed_minor (e : CoefficientRgEdge) (U : SourceWord → Raw)
    (M dM : Matrix (Fin 2) (Fin 2) ℂ) (L R : Raw → ℂ)
    (hL : L (U []) = 0) (hR : R (U []) = 0) :
    allocate [e, e] U (fun K : Fin 1 → Raw => jetGramEntryMark M dM 0 1 * L (K 0)) =
      (-dM 0 1 * M 1 0) * L (U [e, e]) ∧
    allocate [e, e] U
        (fun K : Fin 2 → Raw => jetGramEntryMark M dM 0 1 * L (K 0) * R (K 1)) =
      (-dM 0 1 * M 1 0) * L (U [e]) * R (U [e]) := by
  rw [allocate_repeated_single, allocate_repeated_pair, (sixLegSignedVariation M dM).2]
  simp [hL, hR]

end TiltedIsing.Impl.RG.Packet3
