-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteCarry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointCoefficient
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource

import Mathlib.Tactic

/-! # The generated positive-source local bilinear -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Both localization tags retain the same source-relative black–white constant
and annihilate every field sector above source order one. -/
theorem item5_project_positive (loc : Loc) (v w : Fin 2)
    (W : (Fin 2 → ℝ × ℝ) → ℂ) (q : Fin 2 → ℝ × ℝ) :
    loc.project 2 1 ![jetBlackLabel v, jetWhiteLabel w] W q = W 0 ∧
    ∀ n m, 1 < m → ∀ (a : Fin n → Fin 4) (V : (Fin n → ℝ × ℝ) → ℂ) p,
      loc.project n m a V p = 0 := by
  constructor
  · apply loc.project_source_bilinear
    fin_cases v <;> fin_cases w <;> decide
  · intro n m hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    rcases n with _ | _ | _ | _ | _ | n <;> intros <;> rfl

/-- The black–white zero-jet coefficient of the local source after exterior
averaging. The factor of two in the injection cancels the averaging factor. -/
theorem item5_sourceLocal_coefficient (e : CoefficientRgEdge)
    (c : Fin 2 → Fin 2 → ℂ) (v w : Fin 2) (x : Fin 2 → Pt) :
    sourceLocal e c 2 (fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i,
      JetMultiIndex.zero)) (fun i => x i + anchor e) = if x = 0 then c v w else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      decide
    simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, sourceBilinearAlternating,
      jetKernelOneStepAlternating, add_sub_cancel_right, Pi.zero_apply, hperm]
    rw [Finset.sum_insert (by decide : (1 : Equiv.Perm (Fin 2)) ∉ {Equiv.swap (0 : Fin 2) 1}),
      Finset.sum_singleton]
    have hz : (fun _ : Fin 2 => (0 : Pt)) = 0 := rfl
    fin_cases v <;> fin_cases w <;>
      norm_num [hz, Equiv.swap_apply_left, Equiv.swap_apply_right,
        infraredLabelFlavor, jetBlackLabel, jetWhiteLabel, Function.comp_apply] <;> ring
  · simp only [hx, ite_false]
    apply item5_sourceLocal_eq_zero_of_unsupported
    intro h
    apply hx
    funext i
    exact add_right_cancel (by simpa only [Pi.zero_apply, zero_add] using congrFun h.2 i)

theorem item5_bilinearSymbol_zero (K : Raw) (e : CoefficientRgEdge) (v w : Fin 2) :
    sourceBilinearSymbol ![jetBlackLabel v, jetWhiteLabel w]
      (bilinear e K ![jetBlackLabel v, jetWhiteLabel w]) 0 =
    ∑' x : Fin 2 → Pt, K 2 (fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i,
      JetMultiIndex.zero)) (fun i => x i + anchor e) := by
  have hc : ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) 0).val % 2 ≠
      ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) 1).val % 2 := by
    fin_cases v <;> fin_cases w <;> decide
  simpa only [Loc.project_source_bilinear _ _ hc, bilinear] using
    sourceBilinearSymbol_project_eq .taylor _ hc (bilinear e K _) 0

/-- Reading the injected local coefficient at zero relative momentum recovers
the original flavor entry at every edge. -/
theorem item5_sourceLocal_read (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ)
    (v w : Fin 2) :
    sourceBilinearSymbol ![jetBlackLabel v, jetWhiteLabel w]
      (bilinear e (sourceLocal e c) ![jetBlackLabel v, jetWhiteLabel w]) 0 = c v w := by
  classical
  rw [item5_bilinearSymbol_zero]
  simp_rw [item5_sourceLocal_coefficient]
  rw [tsum_eq_single (0 : Fin 2 → Pt)]
  · simp
  · intro x hx
    simp only [hx, ite_false]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The input with both recursions using the prescribed pairing table. -/
noncomputable def sourcePrepared (B : Item5PrimitivePrefix D) (j : ℕ) : SourceWord → Raw :=
  D.sourceInput (B.state j) (B.sourcePrefix j) (B.source j)

/-- The source-relative production read with an independent pairing. -/
noncomputable def bilinearRead (B : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (v w : Fin 2) : ℂ :=
  sourceBilinearSymbol ![jetBlackLabel v, jetWhiteLabel w]
    (bilinear e (orderedField (B.paired j) (B.sourcePrepared j) [e])
      ![jetBlackLabel v, jetWhiteLabel w]) 0

/-- Shell zero takes its direct local component from the actual source endpoint. -/
noncomputable def sourceCarry (B : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (v w : Fin 2) : ℂ :=
  if j = 0 then sourceBilinearSymbol ![jetBlackLabel v, jetWhiteLabel w]
    (bilinear e (B.initial (e, [])) ![jetBlackLabel v, jetWhiteLabel w]) 0
  else B.source j e v w

/-- Subtract the direct carry in the input units before dividing by the
prescribed zero-source reference divisor. -/
noncomputable def bilinearIncrement (B : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  (B.bilinearRead j e v w - B.sourceCarry j e v w) / (1 + B.outgoing j)

/-- Only the singleton word contributes to the positive local projection. -/
noncomputable def positiveBeta (B : Item5PrimitivePrefix D) (j : ℕ) : SourceWord → Raw
  | [e] => sourceLocal e (B.bilinearIncrement j e)
  | _ => fun _ _ _ => 0

/-- On a production history the readout uses the same source prefix, pairing
and prepared input as the chart readout. -/
theorem ofExpansion_bilinearRead (B : Item5Expansion D) (ref : ReferenceScalar)
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (ofExpansion B ref).bilinearRead j e v w =
      D.sourceRead (B.state j).1
        (D.sourceInput (B.state j) (D.sourcePrefix B.state B.initial B.source j) (B.source j))
        e ![jetBlackLabel v, jetWhiteLabel w] := by
  have hs : (ofExpansion B ref).state j = B.state j := by
    unfold state Item5Expansion.state
    rw [ofExpansion_ordinaryPrefix]
    rfl
  simp only [bilinearRead, sourcePrepared, hs, ofExpansion_sourcePrefix]
  rfl

/-- The cutoff is applied to the actual shell-zero endpoint read. At positive
shells the local injection survives precisely when its relative position is kept. -/
noncomputable def jointFiniteSourceCarry (B : Item5PrimitivePrefix D)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  if j = 0 then
    ∑ x ∈ P, bilinear e (B.initial (e, [])) ![jetBlackLabel v, jetWhiteLabel w]
      (fun _ => JetMultiIndex.zero) x
  else if 0 ∈ P then B.source j e v w else 0

/-- The localized finite observation applies the same relative position cutoff
to the shell read and to the direct carry. -/
noncomputable def jointFiniteBilinearIncrement (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  (B.jointFiniteOneSourceRead F P j e v w - B.jointFiniteSourceCarry P j e v w) /
    (1 + B.outgoing j)

/-- Common finite placement cutoff on the generated positive local projection. -/
noncomputable def jointFinitePositiveBeta (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) : SourceWord → Raw
  | [e] => sourceLocal e (B.jointFiniteBilinearIncrement F P j e)
  | _ => fun _ _ _ => 0

/-- At a positive shell the inherited singleton has no zero-jet carry.
The whole uncontracted read is the local injection on the same cutoff. -/
theorem jointFiniteSourceCarry_succ_eq_input (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    B.jointFiniteSourceCarry P (j + 1) e v w =
      ∑ x ∈ P, bilinear e (B.jointFiniteInput F (j + 1) [e])
        ![jetBlackLabel v, jetWhiteLabel w] (fun _ => JetMultiIndex.zero) x := by
  classical
  let a : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  have ha : jetWordOrder a = 0 := by simp [a, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  simp only [jointFiniteSourceCarry, Nat.succ_ne_zero, ite_false]
  calc
    _ = ∑ x ∈ P, if x = 0 then B.source (j + 1) e v w else 0 := by
      rw [Finset.sum_ite_eq']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      change B.jointFiniteInput F (j + 1) [e] 2 a (fun i => x i + anchor e) = _
      simp only [jointFiniteInput, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize]
      rw [B.jointFiniteSource_singleton_order_zero F j e a _ ha, mul_zero, zero_add]
      exact item5_sourceLocal_coefficient e _ v w x

/-- The actual shell-zero carry agrees with the finite input when the
incoming ratio is zero. -/
theorem jointFiniteSourceCarry_zero_eq_input (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (hz : (B.history 0).2 = 0)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    B.jointFiniteSourceCarry P 0 e v w =
      ∑ x ∈ P, bilinear e (B.jointFiniteInput F 0 [e])
        ![jetBlackLabel v, jetWhiteLabel w] (fun _ => JetMultiIndex.zero) x := by
  have h := B.jointFiniteInput_zero_positive F hz (fun _ : Fin 1 => e)
  simp only [List.ofFn_succ, List.ofFn_zero] at h
  simp only [jointFiniteSourceCarry, ite_true, h]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
