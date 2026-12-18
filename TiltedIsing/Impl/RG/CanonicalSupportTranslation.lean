-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicWitness

/-! # Translation of support paths and compatibility

§4.1.1 [`sec:canonical-extension`]. The maps below use paths inside the full periodic lift
of the support; no ambient-connectivity predicate is substituted.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance canonicalSupportTranslationSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

private theorem canonicalSqStarAdj_add_iff (x y t : Square) :
    SqStarAdj (x+t) (y+t) ↔ SqStarAdj x y := by
  simp [SqStarAdj,Prod.ext_iff,Prod.add_def]

/-- Complete lifted supports transform by the same transverse translation. -/
theorem canonicalSupportLift_mem_translation {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : Square) :
    x ∈ periodicSupportLift (canonicalSupportTranslation v D) ↔
      x-(-(v.1,v.2.1)) ∈ periodicSupportLift D := by
  change QuotientAddGroup.mk x ∈ canonicalSupportTranslation v D ↔ _
  rw [mem_canonicalSupportTranslation]
  change QuotientAddGroup.mk x+QuotientAddGroup.mk (v.1,v.2.1) ∈ D ↔
    QuotientAddGroup.mk (x-(-(v.1,v.2.1))) ∈ D
  simp only [sub_neg_eq_add,QuotientAddGroup.mk_add]

/-- The inverse is the opposite spatial translation. -/
theorem canonicalSupportTranslation_inverse {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    canonicalSupportTranslation (-v) (canonicalSupportTranslation v D) = D := by
  ext q
  rw [mem_canonicalSupportTranslation,mem_canonicalSupportTranslation]
  have hn : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) ((-v).1,(-v).2.1) =
      -QuotientAddGroup.mk (v.1,v.2.1) := by
    change QuotientAddGroup.mk (-((v.1,v.2.1) : Square)) = _
    simp only [QuotientAddGroup.mk_neg]
  rw [hn]
  simp

private theorem canonicalSupportConnected_forward {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    PeriodicSupportConnected (canonicalSupportTranslation v D) := by
  let t : HexCoord := -(v.1,v.2.1)
  let f : periodicSupportLift D →
      periodicSupportLift (canonicalSupportTranslation v D) := fun x =>
    ⟨x.val + t, by
      rw [canonicalSupportLift_mem_translation]
      simpa [t] using x.property⟩
  have hwalkMap {a b : periodicSupportLift D}
      (p : (sqStarGraph.induce (periodicSupportLift D)).Walk a b) :
      Nonempty ((sqStarGraph.induce
        (periodicSupportLift (canonicalSupportTranslation v D))).Walk
          (f a) (f b)) := by
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil⟩
    | @cons a b c hab p ih =>
      obtain ⟨p'⟩ := ih
      refine ⟨SimpleGraph.Walk.cons ?_ p'⟩
      change SqStarAdj (a.val + t) (b.val + t)
      exact (canonicalSqStarAdj_add_iff a.val b.val t).mpr hab
  refine ⟨?_, ?_⟩
  · obtain ⟨q,hq⟩ := hD.1
    exact ⟨q-QuotientAddGroup.mk (v.1,v.2.1),by
      rw [mem_canonicalSupportTranslation]
      simpa using hq⟩
  · intro a b
    have ha : a.val - t ∈ periodicSupportLift D := by
      exact (canonicalSupportLift_mem_translation v D a.val).mp a.property
    have hb : b.val - t ∈ periodicSupportLift D := by
      exact (canonicalSupportLift_mem_translation v D b.val).mp b.property
    let a₀ : periodicSupportLift D := ⟨a.val - t, ha⟩
    let b₀ : periodicSupportLift D := ⟨b.val - t, hb⟩
    obtain ⟨c, hcb, hp⟩ := hD.2 a₀ b₀
    obtain ⟨p⟩ := hp
    have hstart : f a₀ = a := by
      apply Subtype.ext
      simp [f, a₀, t]
    have hp' : Nonempty ((sqStarGraph.induce
        (periodicSupportLift (canonicalSupportTranslation v D))).Walk
          a (f c)) := by
      have hwalk := hwalkMap p
      rw [hstart] at hwalk
      exact hwalk
    refine ⟨f c, ?_, hp'⟩
    change QuotientAddGroup.mk (c.val + t) = QuotientAddGroup.mk b.val
    calc
      QuotientAddGroup.mk (c.val + t) =
          QuotientAddGroup.mk c.val + QuotientAddGroup.mk t := by simp
      _ = QuotientAddGroup.mk b₀.val + QuotientAddGroup.mk t := congrArg
        (fun v : TransverseTorus n Θ₁ Θ₂ => v + QuotientAddGroup.mk t) hcb
      _ = QuotientAddGroup.mk b.val := by
        change QuotientAddGroup.mk (b.val - t) + QuotientAddGroup.mk t = _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        ext <;> simp [t]

/-- Paths inside a periodic support are preserved in both directions. -/
theorem periodicSupportConnected_latticeShift_iff {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    PeriodicSupportConnected (canonicalSupportTranslation v D) ↔ PeriodicSupportConnected D := by
  constructor
  · intro h
    simpa only [canonicalSupportTranslation_inverse] using
      canonicalSupportConnected_forward (-v) (canonicalSupportTranslation v D) h
  · exact canonicalSupportConnected_forward v D

/-- A common translation preserves separation of the whole periodic lifts. -/
theorem periodicMixedCompatible_latticeShift_iff {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (D E : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicMixedCompatible (canonicalSupportTranslation v D) (canonicalSupportTranslation v E) ↔
      periodicMixedCompatible D E := by
  have hf (v : Cube) (D E : Finset (TransverseTorus n Θ₁ Θ₂))
      (h : periodicMixedCompatible D E) :
      periodicMixedCompatible (canonicalSupportTranslation v D) (canonicalSupportTranslation v E) := by
    intro x hx y hy hxy
    have hx' := (canonicalSupportLift_mem_translation v D x).mp hx
    have hy' := (canonicalSupportLift_mem_translation v E y).mp hy
    apply h (x-(-(v.1,v.2.1))) hx' (y-(-(v.1,v.2.1))) hy'
    rcases hxy with hxy | hxy
    · exact Or.inl (congrArg (fun x : Square => x-(-(v.1,v.2.1))) hxy)
    · apply Or.inr
      simpa only [sub_neg_eq_add] using (canonicalSqStarAdj_add_iff x y (v.1,v.2.1)).mpr hxy
  constructor
  · intro h
    simpa only [canonicalSupportTranslation_inverse] using
      hf (-v) (canonicalSupportTranslation v D) (canonicalSupportTranslation v E) h
  · exact hf v D E

end
end TiltedIsing.Impl.RG
