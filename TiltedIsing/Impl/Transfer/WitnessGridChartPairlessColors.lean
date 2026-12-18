-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex
import Mathlib.Tactic

/-! # Complete-word color masks in the pairless sector -/

public section
open Classical
namespace TiltedIsing.Impl.Transfer
open RG

private theorem univSelection_role {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e) (hS : ∀ i, (S i).val = Finset.univ)
    (a : (i : Fin r) → Fin (f i) → JetLeg) :
    jetKernelOneStepInputRole S a = fun _ => .external := by
  funext j
  simp [jetKernelOneStepInputRole, hS]

/-- Every slot of the single input word is retained. -/
@[expose] noncomputable def witnessGridCompleteSelection (k : ℕ) :
    JetKernelOneStepSelections (fun _ : Fin 1 => k + 2) (fun _ => k + 2) :=
  fun _ => ⟨Finset.univ, by simp⟩

private theorem witnessGridCompleteSelection_role (k : ℕ) (b : Fin (k + 2) → Bool) :
    jetKernelOneStepInputRole (witnessGridCompleteSelection k)
      (fun _ j => jetKernelOneStepColorRepresentative (b j)) = fun _ => .external :=
  univSelection_role _ (fun _ => rfl) _

/-- The degree-`k+2` datum that retains all slots in the given complete-word
color sector. -/
@[expose] noncomputable def witnessGridPairlessColor (k : ℕ) (hk : Even (k + 2))
    (b : Fin (k + 2) → Bool) : JetKernelOneStepColorDatum 1 where
  arity_pos := by omega
  degree := fun _ => k
  retained := fun _ => k + 2
  selection := witnessGridCompleteSelection k
  color := fun _ => b
  balanced := by
    rw [witnessGridCompleteSelection_role k b]
    simp [firstTreeRoleCount]
  nonconstant := by
    rw [jetKernelOneStepInputRole_external_count]
    simp
  even := fun _ => hk

/-- Complete retention leaves exactly zero fast pairs. -/
theorem witnessGridPairlessColor_pairs (k : ℕ) (hk : Even (k + 2))
    (b : Fin (k + 2) → Bool) : (witnessGridPairlessColor k hk b).pairs = 0 := by
  unfold JetKernelOneStepColorDatum.pairs
  change firstTreeRoleCount (jetKernelOneStepInputRole (witnessGridCompleteSelection k)
    (fun _ j => jetKernelOneStepColorRepresentative (b j))) .fastBlack = 0
  rw [witnessGridCompleteSelection_role k b]
  simp [firstTreeRoleCount]

/-- The output of a complete-retention datum has the original degree. -/
theorem witnessGridPairlessColor_external (k : ℕ) (hk : Even (k + 2))
    (b : Fin (k + 2) → Bool) : (witnessGridPairlessColor k hk b).external = k + 2 := by
  rw [JetKernelOneStepColorDatum.external_eq]
  simp [witnessGridPairlessColor]

/-- At a specified output degree, the pairless data are precisely the
complete-word color masks. -/
theorem witnessGridPairlessColor_exists (d : JetKernelOneStepColorDatum 1) (hp : d.pairs = 0)
    {k : ℕ} (he : d.external = k + 2) (hk : Even (k + 2)) :
    ∃ b, witnessGridPairlessColor k hk b = d := by
  have hcount := d.total_degree
  rw [Fin.sum_univ_one, hp, he, zero_add] at hcount
  have hd (i : Fin 1) : d.degree i = k := by
    rw [Subsingleton.elim i (0 : Fin 1)]
    omega
  have hd' : d.degree = fun _ => k := funext hd
  have hr : d.retained = fun _ => k + 2 := by
    have h := d.external_eq
    rw [he, Fin.sum_univ_one] at h
    exact funext (fun i => (congrArg d.retained (Subsingleton.elim i 0)).trans h.symm)
  have hS (i : Fin 1) : (d.selection i).val = Finset.univ := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact witnessGridPairlessSelection_eq_univ d hp
  cases d with
  | mk hpos degree retained S color hbal hnon heven =>
    change degree = _ at hd'
    change retained = _ at hr
    subst degree
    subst retained
    have hS' : S = witnessGridCompleteSelection k := funext fun i => Subtype.ext (hS i)
    subst S
    have hc : color = fun _ => color 0 := funext fun i => congrArg color (Subsingleton.elim i 0)
    refine ⟨color 0, ?_⟩
    unfold witnessGridPairlessColor
    congr 1
    exact hc.symm

private theorem relabel_heq_of_role_eq {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) {u v : Fin N → FirstTreeFieldRole}
    (h : u = v)
    (hu : firstTreeRoleCount u .fastWhite = firstTreeRoleCount u .fastBlack)
    (hv : firstTreeRoleCount v .fastWhite = firstTreeRoleCount v .fastBlack) :
    HEq (firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum u hu))
      (firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum v hv)) := by
  cases h
  rfl

/-- The complete-word carrier and its occurrence order are independent of
the color mask when all slots are retained. -/
theorem witnessGridPairlessColor_family_heq (k : ℕ) (hk : Even (k + 2))
    (b c : Fin (k + 2) → Bool) :
    HEq (witnessGridPairlessColor k hk b).family (witnessGridPairlessColor k hk c).family := by
  unfold JetKernelOneStepColorDatum.family jetKernelOneStepColorFamily
  refine relabel_heq_of_role_eq _ ?_ _ _
  exact (witnessGridCompleteSelection_role k b).trans (witnessGridCompleteSelection_role k c).symm

end TiltedIsing.Impl.Transfer
