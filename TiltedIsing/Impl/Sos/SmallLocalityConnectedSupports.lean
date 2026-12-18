-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityComponents

/-! # Connected supports before and after lifting

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A separated component support on an embedded transverse
patch is connected on the plane exactly when its quotient image is connected.
The converse checks every lifted step, including collapsed quotient steps.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Connectedness of an embedded support is equivalent to the source
quotient path condition. No assumption that a quotient path has distinct
successive vertices is made. -/
theorem sosSmallLocality_support_connected_iff
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (D V : Set Square) (hDV : D ⊆ V)
    (hnb : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V) :
    SqStarConnected D ↔ AxisQuotientSqStarConnected i
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) := by
  constructor
  · intro hconn q r hq hr
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨y, hy, rfl⟩ := hr
    have hp := hconn hx hy
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hp hab ih =>
      exact (ih hab.1).tail ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩,
        a, b, rfl, rfl, hab.2.2⟩
  · intro hconn x y hx hy
    have hp := hconn _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have hgo : ∀ {a b : AxisSquareTorus n Θ₁ Θ₂ i},
        Relation.ReflTransGen (fun a b =>
          a ∈ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D ∧
          b ∈ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D ∧
          AxisQuotientSqStarAdj i a b) a b →
        ∀ x ∈ D, (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) = a →
        ∀ y ∈ D, (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) = b →
        Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ SqStarAdj a b) x y := by
      intro a b p
      induction p with
      | refl =>
        intro x hx hxa y hy hya
        have hxy := hV (hDV hx) (hDV hy) (hxa.trans hya.symm)
        subst y
        exact Relation.ReflTransGen.refl
      | @tail a b p hab ih =>
        intro x hx hxa y hy hya
        obtain ⟨z, hz, hza⟩ := hab.1
        have hprev := ih x hx hxa z hz hza
        by_cases hzy : z = y
        · simpa only [hzy] using hprev
        · have hadj : AxisQuotientSqStarAdj i
              (QuotientAddGroup.mk z : AxisSquareTorus n Θ₁ Θ₂ i)
              (QuotientAddGroup.mk y) := by
            rw [hza, hya]
            exact hab.2.2
          exact hprev.tail ⟨hz, hy,
            (sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ i D V hDV hnb hV hz hy).mp hadj⟩
    exact hgo hp x hx rfl y hy rfl

end
end TiltedIsing.Impl.Sos
end
