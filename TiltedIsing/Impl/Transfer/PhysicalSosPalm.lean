-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosMatchingFibers
public import TiltedIsing.Impl.Transfer.PhysicalSosSortingCovariance
public import TiltedIsing.Impl.Transfer.PhysicalSosAverageInvariance

/-! # Common horizontal-face rooting of the SOS triple.
The section fixes the height of
the final reference at the origin, using the same shift for all three surfaces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The final reference transports with the common lift. -/
theorem physicalSosFinal_translate {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    physicalSosFinalHeight (physicalHmsosTranslate v S.1) =
      physicalHmsosTranslate v (physicalSosFinalHeight S.1) :=
  (physicalSosSorting_translate n Θ₁ Θ₂ S.1 S.2 v).2

/-- The common diagonal root relation for complete SOS histories. -/
def physicalSosDiagonalSetoid (n Θ₁ Θ₂ : ℕ+) :
    Setoid (PhysicalSosHeightClass n Θ₁ Θ₂) where
  r S T := ∃ k : ℤ, T = physicalSosHeightAction (k,k,k) S
  iseqv := by
    refine ⟨fun S => ⟨0, (physicalSosHeightAction_zero S).symm⟩, ?_, ?_⟩
    · rintro S T ⟨k,rfl⟩
      refine ⟨-k,?_⟩
      rw [physicalSosHeightAction_comp]
      rw [show ((-k,-k,-k)+(k,k,k) : ℤ × ℤ × ℤ) = 0 by ext <;> simp]
      change S = physicalSosHeightAction 0 S
      exact (physicalSosHeightAction_zero S).symm
    · rintro S T U ⟨k,rfl⟩ ⟨l,rfl⟩
      exact ⟨l+k, by rw [physicalSosHeightAction_comp]; rfl⟩

/-- Joint SOS histories modulo a common diagonal lift. -/
abbrev PhysicalSosDiagonalOrbit (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (physicalSosDiagonalSetoid n Θ₁ Θ₂)

/-- The horizontal-face section: the final reference's face above `(0,0)`
has height zero. -/
abbrev PhysicalSosPalmSection (n Θ₁ Θ₂ : ℕ+) :=
  {S : PhysicalSosHeightClass n Θ₁ Θ₂ // physicalSosFinalHeight S.1 0 = 0}

/-- The horizontal-face event on the projected origin triangle.
It asks for a common lift with a horizontal reference face at height zero. -/
def physicalSosPalmEvent {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) : Prop :=
  ∃ S : PhysicalSosPalmSection n Θ₁ Θ₂, Quotient.mk _ S.1 = q

/-- The reference height at the origin grows strictly with the diagonal lift.
This gives uniqueness of the face-rooted representative. -/
theorem physicalSosFinal_diagonal_strictMono {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    StrictMono (fun k : ℤ => physicalSosFinalHeight
      (physicalHmsosTranslate (k,k,k) S.1) 0) := by
  have hs := SosSorting.physicalSosSortedStages n Θ₁ Θ₂ S.1 S.2
  have hx (y : ℤ) : Antitone (fun x => physicalSosFinalHeight S.1 (x,y)) :=
    antitone_int_of_succ_le (fun x => hs.2.2.1 (x,y))
  have hy (x : ℤ) : Antitone (fun y => physicalSosFinalHeight S.1 (x,y)) :=
    antitone_int_of_succ_le (fun y => hs.2.2.2 (x,y))
  apply strictMono_int_of_lt_succ
  intro k
  rw [physicalSosFinal_translate S,physicalSosFinal_translate S]
  simp only [physicalHmsosTranslate,Prod.fst_zero,Prod.snd_zero,zero_sub]
  have h₁ := hx (-(k+1)) (show -(k+1) ≤ -k by omega)
  have h₂ := hy (-k) (show -(k+1) ≤ -k by omega)
  dsimp at h₁ h₂
  omega

/-- The physical root carried to the common reference-face root. -/
def physicalSosPalmCommonRoot {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : PhysicalSosPalmSection n Θ₁ Θ₂ := by
  let H : PhysicalSosHeightClass n Θ₁ Θ₂ := ⟨S.1,S.2.2⟩
  refine ⟨physicalSosHeightAction (0,0,-physicalSosFinalHeight S.1 0) H, ?_⟩
  rw [show (physicalSosHeightAction _ H).1 = physicalHmsosTranslate _ S.1 from rfl,
    physicalSosFinal_translate H]
  change physicalSosFinalHeight S.1 (0,0) + -physicalSosFinalHeight S.1 (0,0) = 0
  omega

/-- Physical rooting and common reference-face rooting are equivalent. -/
def physicalSosPalmSectionEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosRoot n Θ₁ Θ₂ ≃ PhysicalSosPalmSection n Θ₁ Θ₂ where
  toFun := physicalSosPalmCommonRoot
  invFun S := physicalSosRootOfHeight S.1
  left_inv S := by
    apply Subtype.ext
    funext x
    have hz : S.1 (0,0) = 0 := S.2.1
    simp [physicalSosPalmCommonRoot,physicalSosRootOfHeight,physicalSosHeightAction,physicalHmsosTranslate,hz]
  right_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have h := congrFun (physicalSosFinal_translate S.1 (0,0,-S.1.1 0)) 0
    have hz : physicalSosFinalHeight S.1.1 (0,0) = 0 := S.2
    have he : physicalSosFinalHeight
        (physicalHmsosTranslate (0,0,-S.1.1 0) S.1.1) 0 = -S.1.1 0 := by
      rw [physicalSosFinal_translate S.1]
      change physicalSosFinalHeight S.1.1 (0,0) + -S.1.1 0 = _
      rw [hz,zero_add]
    change physicalHmsosTranslate (0,0,-physicalSosFinalHeight
      (physicalHmsosTranslate (0,0,-S.1.1 0) S.1.1) 0)
      (physicalHmsosTranslate (0,0,-S.1.1 0) S.1.1) x = S.1.1 x
    rw [he]
    simp [physicalHmsosTranslate]

/-- A diagonal orbit has at most one common reference-face root. -/
theorem physicalSosPalmSection_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (fun S : PhysicalSosPalmSection n Θ₁ Θ₂ =>
      (Quotient.mk _ S.1 : PhysicalSosDiagonalOrbit n Θ₁ Θ₂)) := by
  intro S T h
  obtain ⟨k,hk⟩ := Quotient.exact h
  have he : physicalSosFinalHeight (physicalHmsosTranslate (k,k,k) S.1.1) 0 =
      physicalSosFinalHeight (physicalHmsosTranslate (0,0,0) S.1.1) 0 := by
    change physicalSosFinalHeight (physicalSosHeightAction (k,k,k) S.1).1 0 = _
    rw [← hk,T.2]
    have hz : physicalHmsosTranslate (0,0,0) S.1.1 = S.1.1 := by
      funext x
      simp [physicalHmsosTranslate]
    rw [hz,S.2]
  have hk0 := (physicalSosFinal_diagonal_strictMono S.1).injective he
  subst k
  apply Subtype.ext
  change T.1 = physicalSosHeightAction 0 S.1 at hk
  exact (physicalSosHeightAction_zero S.1).symm.trans hk.symm

/-- The horizontal-face event is precisely the common-root section. -/
def physicalSosPalmEventEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosPalmSection n Θ₁ Θ₂ ≃
      {q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ // physicalSosPalmEvent q} :=
  Equiv.ofBijective (fun S => ⟨Quotient.mk _ S.1,S,rfl⟩) ⟨
    fun S T h => physicalSosPalmSection_injective n Θ₁ Θ₂ (congrArg Subtype.val h), by
      rintro ⟨q,S,h⟩; exact ⟨S,Subtype.ext h⟩⟩

/-- Common rooting preserves the complete two-step Boltzmann weight. -/
theorem physicalSosPalmCommonRoot_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalSosHeightWeight β (physicalSosPalmCommonRoot S).1 =
      physicalSosAtomWeight β n Θ₁ Θ₂ S :=
  physicalSosHeightWeight_action β _ ⟨S.1,S.2.2⟩

end
end TiltedIsing.Impl.Transfer
