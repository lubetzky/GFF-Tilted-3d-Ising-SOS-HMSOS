-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasReferenceReindex

/-! # Transporting marked gas groups along object equivalences -/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open Relation
open scoped Classical
noncomputable section

variable {ι κ : Type*} (e : ι ≃ κ) (r : ι → ι → Prop) (s : κ → κ → Prop)

/-- Reindexing a configuration preserves membership in its support. -/
theorem mem_support_domCongr (c : ι →₀ ℕ) (a : ι) :
    e a ∈ ((Finsupp.domCongr e) c).support ↔ a ∈ c.support := by
  simp [Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- One direction of group transport under an overlap-preserving equivalence. -/
theorem isGroup_domCongr_forward (h : ∀ a b, r a b → s (e a) (e b))
    (c : ι →₀ ℕ) (hc : IsGroup r c) : IsGroup s ((Finsupp.domCongr e) c) := by
  obtain ⟨hne, hc⟩ := hc
  refine ⟨?_, ?_⟩
  · intro hz
    apply hne
    exact (Finsupp.domCongr e).injective (by simpa using hz)
  · intro a ha b hb
    let x := e.symm a
    let y := e.symm b
    have hx : x ∈ c.support := (mem_support_domCongr e c x).mp (by simpa [x] using ha)
    have hy : y ∈ c.support := (mem_support_domCongr e c y).mp (by simpa [y] using hb)
    have hp := hc x hx y hy
    have hm : ReflTransGen (SuppRel s ((Finsupp.domCongr e) c)) (e x) (e y) := by
      apply ReflTransGen.lift e (fun u v huv => ?_) x y hp
      exact ⟨(mem_support_domCongr e c u).mpr huv.1,
        (mem_support_domCongr e c v).mpr huv.2.1, h u v huv.2.2⟩
    simpa [x, y] using hm

/-- An overlap-preserving object equivalence transports connected groups. -/
theorem isGroup_domCongr (h : ∀ a b, r a b ↔ s (e a) (e b)) (c : ι →₀ ℕ) :
    IsGroup r c ↔ IsGroup s ((Finsupp.domCongr e) c) := by
  constructor
  · exact isGroup_domCongr_forward e r s (fun a b => (h a b).mp) c
  · intro hc
    have h' := isGroup_domCongr_forward e.symm s r (fun a b hab => by
      apply (h (e.symm a) (e.symm b)).mpr
      simpa using hab) ((Finsupp.domCongr e) c) hc
    have he : (Finsupp.domCongr e.symm) ((Finsupp.domCongr e) c) = c := by
      rw [← Finsupp.domCongr_symm]
      exact (Finsupp.domCongr e).symm_apply_apply c
    rwa [he] at h'

/-- A footprint-preserving object equivalence preserves the union pattern. -/
theorem GasData.pattern_domCongr {Face : Type} (G H : GasData Face)
    (e : G.Obj ≃ H.Obj) (hf : ∀ o, G.foot o = H.foot (e o)) (c : G.Config) :
    H.pattern ((Finsupp.domCongr e) c) = G.pattern c := by
  ext q
  simp only [GasData.pattern, Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hq⟩
    refine ⟨e.symm o, (mem_support_domCongr e c _).mp ?_, ?_⟩
    · simpa using ho
    · rw [hf]
      simpa using hq
  · rintro ⟨o, ho, hq⟩
    exact ⟨e o, (mem_support_domCongr e c o).mpr ho, (hf o) ▸ hq⟩

/-- A footprint-preserving object equivalence induces an equivalence of groups at a pattern. -/
def GasData.groupsAtEquivOfObjects {Face : Type} (G H : GasData Face)
    (e : G.Obj ≃ H.Obj) (hf : ∀ o, G.foot o = H.foot (e o)) (P : Finset Face) :
    G.GroupsAt P ≃ H.GroupsAt P := by
  let E : G.Config ≃ H.Config := (Finsupp.domCongr e).toEquiv
  have hg : ∀ c : G.Config, IsGroup G.ov c ↔ IsGroup H.ov (E c) := by
    intro c
    apply isGroup_domCongr
    intro a b
    simp only [GasData.ov, ← hf a, ← hf b]
  have hp : ∀ c : G.Config, H.pattern (E c) = G.pattern c :=
    GasData.pattern_domCongr G H e hf
  exact E.subtypeEquiv fun c => by
    change (IsGroup G.ov c ∧ G.pattern c = P) ↔
      (IsGroup H.ov (E c) ∧ H.pattern (E c) = P)
    rw [← hg c, hp c]

end
end TiltedIsing.Impl.Interface.MarkedGas
