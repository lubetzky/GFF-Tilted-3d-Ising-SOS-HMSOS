-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import Mathlib.Tactic

/-! # Finite lattice datum fibres at fixed incoming degrees -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- A canonical lattice datum at fixed incoming degrees has only its retained subsets and
colour words left to choose. In particular one can sum its whole degree fibre finitely. -/
theorem routeB_latticeDatum_finite_degreeFibre {r : ℕ} (d : Fin r → ℕ) :
    Finite {a : JetKernelOneStepColorDatum r // a.degree = d} := by
  let F := {a : JetKernelOneStepColorDatum r // a.degree = d}
  let encode (a : F) :
      (∀ i, Finset (Fin (d i+2))) × (∀ i, Fin (d i+2) → Bool) :=
    (fun i => (a.val.selection i).val.map (finCongr (congrArg (·+2) (congrFun a.property i))).toEmbedding,
      fun i l => a.val.color i (Fin.cast (congrArg (·+2) (congrFun a.property i).symm) l))
  refine Finite.of_injective encode fun a b h => Subtype.ext ?_
  rcases a with ⟨⟨_,da,ra,sa,ca,_,_,_⟩,ha⟩
  rcases b with ⟨⟨_,db,rb,sb,cb,_,_,_⟩,hb⟩
  change da = d at ha
  change db = d at hb
  subst da
  subst db
  have hSel (i : Fin r) : (sa i).val = (sb i).val := by
    have h := congrFun (congrArg Prod.fst h) i
    simpa [encode] using h
  have hRet : ra = rb := funext fun i =>
    (sa i).property.symm.trans ((congrArg Finset.card (hSel i)).trans (sb i).property)
  subst rb
  have hS : sa = sb := funext fun i => Subtype.ext (hSel i)
  subst sb
  have hC : ca = cb := by
    have h := congrArg Prod.snd h
    simpa [encode] using h
  subst cb
  rfl

/-- The fibre of the dependent arity-degree key is the fixed-arity datum fibre. -/
noncomputable def routeB_branchingDegreeFibreEquiv
    (r : ℕ) (d : Fin (r+2) → ℕ) :
    {a : Σ k, JetKernelOneStepColorDatum (k+2) //
      (⟨a.1,a.2.degree⟩ : Σ k : ℕ, Fin (k+2) → ℕ) = ⟨r,d⟩} ≃
      {a : JetKernelOneStepColorDatum (r+2) // a.degree = d} := by
  refine (Equiv.ofBijective (fun a : {a : JetKernelOneStepColorDatum (r+2) // a.degree = d} =>
    ⟨⟨r,a.val⟩, congrArg (Sigma.mk r) a.property⟩) ⟨?_,?_⟩).symm
  · intro a b h
    have h' : (⟨r,a.val⟩ : Σ k, JetKernelOneStepColorDatum (k+2)) = ⟨r,b.val⟩ :=
      congrArg Subtype.val h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  · rintro ⟨⟨k,a⟩,h⟩
    have hk := congrArg Sigma.fst h
    change k = r at hk
    subst k
    exact ⟨⟨a,eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩,rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
