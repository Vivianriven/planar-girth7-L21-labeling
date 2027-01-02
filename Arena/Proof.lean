import Arena.Spec
import Std
import Init.Data.List.Find
import Init.Data.List.FinRange

-- Source: Arena.LeafExtension
section Flattened_Arena_LeafExtension
          
                 

namespace Arena.P002Foundations

open Arena.Spec

/-- The exact edge-label separation predicate used by the frozen target. -/
def L21Far (x y : Fin 10) : Prop :=
  (Int.ofNat x.val - Int.ofNat y.val).natAbs ≥ 2

/-- Three fixed even labels chosen as a function of the neighbour label. -/
def threeFarCandidates (a : Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  if a.val ≤ 1 then
    (⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩)
  else if a.val ≤ 3 then
    (⟨0, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩)
  else if a.val ≤ 5 then
    (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨8, by omega⟩)
  else if a.val ≤ 7 then
    (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)
  else
    (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)

theorem threeFarCandidates_spec (a : Fin 10) :
    L21Far (threeFarCandidates a).1 a ∧
    L21Far (threeFarCandidates a).2.1 a ∧
    L21Far (threeFarCandidates a).2.2 a ∧
    (threeFarCandidates a).1 ≠ (threeFarCandidates a).2.1 ∧
    (threeFarCandidates a).1 ≠ (threeFarCandidates a).2.2 ∧
    (threeFarCandidates a).2.1 ≠ (threeFarCandidates a).2.2 := by
  by_cases h₁ : a.val ≤ 1
  · simp [threeFarCandidates, h₁, L21Far]
    omega
  · by_cases h₂ : a.val ≤ 3
    · have hlow : 2 ≤ a.val := by omega
      simp [threeFarCandidates, h₁, h₂, L21Far]
      omega
    · by_cases h₃ : a.val ≤ 5
      · have hlow : 4 ≤ a.val := by omega
        simp [threeFarCandidates, h₁, h₂, h₃, L21Far]
        omega
      · by_cases h₄ : a.val ≤ 7
        · have hlow : 6 ≤ a.val := by omega
          simp [threeFarCandidates, h₁, h₂, h₃, h₄, L21Far]
          omega
        · have hlow : 8 ≤ a.val := by omega
          simp [threeFarCandidates, h₁, h₂, h₃, h₄, L21Far]
          omega

theorem three_distinct_not_covered_by_two
    {x y z b c : Fin 10}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ t, (t = x ∨ t = y ∨ t = z) ∧ t ≠ b ∧ t ≠ c := by
  apply Classical.byContradiction
  intro h
  have hx : x = b ∨ x = c := by
    apply Classical.byContradiction
    intro hn
    apply h
    have hxb : x ≠ b := fun heq => hn (Or.inl heq)
    have hxc : x ≠ c := fun heq => hn (Or.inr heq)
    exact ⟨x, Or.inl rfl, hxb, hxc⟩
  have hy : y = b ∨ y = c := by
    apply Classical.byContradiction
    intro hn
    apply h
    have hyb : y ≠ b := fun heq => hn (Or.inl heq)
    have hyc : y ≠ c := fun heq => hn (Or.inr heq)
    exact ⟨y, Or.inr (Or.inl rfl), hyb, hyc⟩
  have hz : z = b ∨ z = c := by
    apply Classical.byContradiction
    intro hn
    apply h
    have hzb : z ≠ b := fun heq => hn (Or.inl heq)
    have hzc : z ≠ c := fun heq => hn (Or.inr heq)
    exact ⟨z, Or.inr (Or.inr rfl), hzb, hzc⟩
  rcases hx with hxb | hxc
  · rcases hy with hyb | hyc
    · exact hxy (hxb.trans hyb.symm)
    · rcases hz with hzb | hzc
      · exact hxz (hxb.trans hzb.symm)
      · exact hyz (hyc.trans hzc.symm)
  · rcases hy with hyb | hyc
    · rcases hz with hzb | hzc
      · exact hyz (hyb.trans hzb.symm)
      · exact hxz (hxc.trans hzc.symm)
    · exact hxy (hxc.trans hyc.symm)

theorem leaf_label_extension
    (neighborLabel distanceTwoLabel₁ distanceTwoLabel₂ : Fin 10) :
    ∃ x : Fin 10,
      L21Far x neighborLabel ∧
      x ≠ distanceTwoLabel₁ ∧ x ≠ distanceTwoLabel₂ := by
  obtain ⟨h₁, h₂, h₃, h12, h13, h23⟩ := threeFarCandidates_spec neighborLabel
  obtain ⟨x, hx, hxb, hxc⟩ :=
    three_distinct_not_covered_by_two (b := distanceTwoLabel₁)
      (c := distanceTwoLabel₂) h12 h13 h23
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, h₁, hxb, hxc⟩
  · exact ⟨_, h₂, hxb, hxc⟩
  · exact ⟨_, h₃, hxb, hxc⟩

end Arena.P002Foundations
end Flattened_Arena_LeafExtension

-- Source: Arena.Foundations
section Flattened_Arena_Foundations
                 

/-!
# P002 1.2.0 foundational formal lemmas

This module imports the exact, pre-freeze 1.2.0 validation copy of Arena.Spec.
It records rotation/face facts and Euler-charge arithmetic only; it does not
prove Arena.Spec.Target.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

@[simp] theorem reverseDart_tail
    (hsym : ∀ u v, A u v → A v u) (d : Dart n A) :
    tail (reverseDart hsym d) = head d := rfl

@[simp] theorem reverseDart_head
    (hsym : ∀ u v, A u v → A v u) (d : Dart n A) :
    head (reverseDart hsym d) = tail d := rfl

theorem reverseDart_involutive
    (hsym : ∀ u v, A u v → A v u) (d : Dart n A) :
    reverseDart hsym (reverseDart hsym d) = d := by
  apply Subtype.ext
  rfl

theorem faceStep_tail
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d) (d : Dart n A) :
    tail (FaceStep hsym rot d) = head d := by
  simp [FaceStep, hrotTail]

theorem faceStep_injective
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂) :
    ∀ ⦃d₁ d₂⦄, FaceStep hsym rot d₁ = FaceStep hsym rot d₂ → d₁ = d₂ := by
  intro d₁ d₂ h
  have hrev : reverseDart hsym d₁ = reverseDart hsym d₂ := hrotInj _ _ h
  have hdouble := congrArg (reverseDart hsym) hrev
  rw [reverseDart_involutive hsym d₁, reverseDart_involutive hsym d₂] at hdouble
  exact hdouble

theorem faceStep_surjective
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A)
    (hrotSurj : ∀ d, ∃ e, rot e = d) :
    ∀ d, ∃ e, FaceStep hsym rot e = d := by
  intro d
  obtain ⟨e, he⟩ := hrotSurj d
  refine ⟨reverseDart hsym e, ?_⟩
  simp [FaceStep, reverseDart_involutive, he]

theorem faceStep_ne_self_of_irrefl
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d) (d : Dart n A) :
    FaceStep hsym rot d ≠ d := by
  intro h
  have ht := congrArg tail h
  rw [faceStep_tail hsym rot hrotTail] at ht
  have huv : A (tail d) (head d) := d.2
  have hvu : A (head d) (tail d) := hsym _ _ huv
  rw [ht] at hvu
  exact hirrefl (tail d) hvu

theorem iterateMap_fixed_of_fixed {β : Type} (f : β → β) (x : β)
    (hfix : f x = x) :
    ∀ k, iterateMap f k x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterateMap]
      rw [hfix, ih]

theorem rotation_no_fixed_point_with_second_dart
    (rot : Dart n A → Dart n A)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (d e : Dart n A) (htail : tail d = tail e) (hne : e ≠ d) :
    rot d ≠ d := by
  intro hfix
  obtain ⟨k, hk⟩ := hrotCycle d e htail
  have hiter : iterateMap rot k d = d := iterateMap_fixed_of_fixed rot d hfix k
  rw [hiter] at hk
  exact hne hk.symm

theorem faceStep_not_immediate_reverse_of_second_dart
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (d : Dart n A)
    (e : Dart n A)
    (htail : tail (reverseDart hsym d) = tail e)
    (hne : e ≠ reverseDart hsym d) :
    FaceStep hsym rot d ≠ reverseDart hsym d := by
  intro h
  exact rotation_no_fixed_point_with_second_dart rot hrotCycle
    (reverseDart hsym d) e htail hne (by simpa [FaceStep] using h)

theorem faceStep_no_fixed_point
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d) :
    ∀ d, FaceStep hsym rot d ≠ d := by
  intro d
  exact faceStep_ne_self_of_irrefl hsym hirrefl rot hrotTail d

theorem iterateMap_succ_left {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterateMap f (k + 1) x = iterateMap f k (f x) := rfl

theorem faceStep_not_period_one
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d) (d : Dart n A) :
    iterateMap (FaceStep hsym rot) 1 d ≠ d := by
  simpa [iterateMap] using faceStep_ne_self_of_irrefl hsym hirrefl rot hrotTail d

def componentFaceStep
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d) :
    ComponentDart n A root → ComponentDart n A root :=
  fun d =>
    ⟨FaceStep hsym rot d.1,
      by
        rw [faceStep_tail hsym rot hrotTail]
        exact Reachable.step d.2 d.1.2⟩

theorem componentFaceStep_ne_self
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d) (d : ComponentDart n A root) :
    componentFaceStep hsym rot root hrotTail d ≠ d := by
  intro h
  exact faceStep_ne_self_of_irrefl hsym hirrefl rot hrotTail d.1
    (congrArg Subtype.val h)

theorem componentFaceStep_injective
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂) :
    ∀ ⦃d₁ d₂⦄,
      componentFaceStep hsym rot root hrotTail d₁ =
        componentFaceStep hsym rot root hrotTail d₂ → d₁ = d₂ := by
  intro d₁ d₂ h
  apply Subtype.ext
  exact faceStep_injective hsym rot hrotInj (congrArg Subtype.val h)

theorem componentFaceStep_surjective
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotSurj : ∀ d, ∃ e, rot e = d) :
    ∀ d, ∃ e, componentFaceStep hsym rot root hrotTail e = d := by
  intro d
  obtain ⟨e, he⟩ := hrotSurj d.1
  have htail : tail d.1 = tail e := by
    rw [← he]
    exact hrotTail e
  have hedge : A (tail d.1) (head e) := by
    rw [htail]
    exact e.2
  have hreach : Reachable n A root (head e) := Reachable.step d.2 hedge
  refine ⟨⟨reverseDart hsym e, hreach⟩, ?_⟩
  apply Subtype.ext
  change FaceStep hsym rot (reverseDart hsym e) = d.1
  rw [← he]
  simp [FaceStep, reverseDart_involutive]

theorem componentFaceStep_bijective
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotSurj : ∀ d, ∃ e, rot e = d) :
    (∀ ⦃d₁ d₂⦄,
      componentFaceStep hsym rot root hrotTail d₁ =
        componentFaceStep hsym rot root hrotTail d₂ → d₁ = d₂) ∧
    (∀ d, ∃ e, componentFaceStep hsym rot root hrotTail e = d) :=
  ⟨componentFaceStep_injective hsym rot root hrotTail hrotInj,
   componentFaceStep_surjective hsym rot root hrotTail hrotSurj⟩

theorem iterateMap_commute
    {α β : Type} (f : α → α) (g : α → β) (h : β → β)
    (hcomm : ∀ x, g (f x) = h (g x)) (k : Nat) (x : α) :
    g (iterateMap f k x) = iterateMap h k (g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      simp only [iterateMap]
      rw [ih (f x), hcomm x]

theorem componentFaceStep_iterate_val
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (k : Nat) (d : ComponentDart n A root) :
    (iterateMap (componentFaceStep hsym rot root hrotTail) k d).1 =
      iterateMap (FaceStep hsym rot) k d.1 := by
  exact iterateMap_commute
    (componentFaceStep hsym rot root hrotTail) Subtype.val
    (FaceStep hsym rot) (by intro x; rfl) k d

theorem faceCode_orbit_iff_component_orbit
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (d e : ComponentDart n A root) :
    faceCode d = faceCode e ↔
      ∃ k, iterateMap (componentFaceStep hsym rot root hrotTail) k d = e := by
  constructor
  · intro hde
    obtain ⟨k, hk⟩ := (hcode d e).mp hde
    refine ⟨k, ?_⟩
    apply Subtype.ext
    exact (componentFaceStep_iterate_val hsym rot root hrotTail k d).trans hk
  · rintro ⟨k, hk⟩
    apply (hcode d e).mpr
    refine ⟨k, ?_⟩
    exact (componentFaceStep_iterate_val hsym rot root hrotTail k d).symm.trans
      (congrArg Subtype.val hk)

theorem faceCode_eq_iterate
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (k : Nat) (d : ComponentDart n A root) :
    faceCode (iterateMap (componentFaceStep hsym rot root hrotTail) k d) = faceCode d := by
  exact ((faceCode_orbit_iff_component_orbit hsym rot root hrotTail
    faceCode hcode d (iterateMap (componentFaceStep hsym rot root hrotTail) k d)).mpr
    ⟨k, rfl⟩).symm

theorem faceCode_constant_on_one_step
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (d : ComponentDart n A root) :
    faceCode (componentFaceStep hsym rot root hrotTail d) = faceCode d := by
  exact ((hcode d (componentFaceStep hsym rot root hrotTail d)).mpr ⟨1, rfl⟩).symm

theorem every_face_code_has_two_distinct_darts
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (faceCount : Nat)
    (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (hcodeSurj : ∀ i, ∃ d, faceCode d = i)
    (i : Fin faceCount) :
    ∃ d e : ComponentDart n A root,
      faceCode d = i ∧ faceCode e = i ∧ d ≠ e := by
  obtain ⟨d, hd⟩ := hcodeSurj i
  let e : ComponentDart n A root := componentFaceStep hsym rot root hrotTail d
  have hde : faceCode e = faceCode d :=
    faceCode_constant_on_one_step hsym rot root hrotTail faceCode hcode d
  have hdne : d ≠ e := by
    intro heq
    have hstepne := componentFaceStep_ne_self hsym hirrefl rot root hrotTail d
    exact hstepne heq.symm
  exact ⟨d, e, hd, hde.trans hd, hdne⟩

theorem planeMap_component_certificate_1_2
    (hsym : ∀ u v, A u v → A v u)
    (hmap : PlaneMap n A hsym) (root : Vertex n)
    (hroot : ∃ v, A root v) :
    ∃ rot : Dart n A → Dart n A,
      (∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂) ∧
      (∀ d, ∃ e, rot e = d) ∧
      (∀ d, tail (rot d) = tail d) ∧
      (∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e) ∧
      (∃ vertexCount edgeCount faceCount : Nat,
        HasFiniteCard (ComponentVertices n A root) vertexCount ∧
        HasFiniteCard (ComponentEdge n A root) edgeCount ∧
        (∃ faceCode : ComponentDart n A root → Fin faceCount,
          (∀ i, ∃ d, faceCode d = i) ∧
          (∀ d e, faceCode d = faceCode e ↔
            ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)) ∧
        vertexCount + faceCount = edgeCount + 2) := by
  rcases hmap with ⟨rot, hrotInj, hrotSurj, hrotTail, hrotCycle, hcomponents⟩
  exact ⟨rot, hrotInj, hrotSurj, hrotTail, hrotCycle, hcomponents root hroot⟩

theorem euler_integer_charge_identity
    (vertexCount edgeCount faceCount : Nat)
    (heuler : vertexCount + faceCount = edgeCount + 2) :
    (4 * (edgeCount : Int) - 6 * (vertexCount : Int) +
      2 * (edgeCount : Int) - 6 * (faceCount : Int)) = -12 := by
  omega

theorem long_face_discharge_arithmetic
    (boundaryLength degreeTwoOccurrences : Nat)
    (hlength : 8 ≤ boundaryLength)
    (hspacing : degreeTwoOccurrences ≤ boundaryLength / 3) :
    (boundaryLength : Int) - 6 - (degreeTwoOccurrences : Int) ≥ 0 := by
  omega

theorem seven_face_discharge_arithmetic
    (degreeTwoOccurrences : Nat)
    (hbound : degreeTwoOccurrences ≤ 1) :
    (7 : Int) - 6 - (degreeTwoOccurrences : Int) ≥ 0 := by
  omega

end Arena.P002Foundations
end Flattened_Arena_Foundations

-- Source: Arena.FinitePigeonhole
section Flattened_Arena_FinitePigeonhole
                        

/-! Elementary finite-injection facts using only `Fin` and Lean Core/Std. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- Delete a selected point from a finite interval, retaining the order of all
other values. -/
def eraseFin {k : Nat} (p x : Fin (k + 1)) (h : x ≠ p) : Fin k :=
  ⟨if x.val < p.val then x.val else x.val - 1, by
    by_cases hlt : x.val < p.val
    · simp only [if_pos hlt]
      omega
    · simp only [if_neg hlt]
      have hne : x.val ≠ p.val := by
        intro heq
        exact h (Fin.ext heq)
      omega⟩

theorem eraseFin_injective {k : Nat} (p : Fin (k + 1)) :
    ∀ {x y : Fin (k + 1)} (hx : x ≠ p) (hy : y ≠ p),
      eraseFin p x hx = eraseFin p y hy → x = y := by
  intro x y hx hy heq
  have hxp : x.val ≠ p.val := fun h => hx (Fin.ext h)
  have hyp : y.val ≠ p.val := fun h => hy (Fin.ext h)
  have hv : (eraseFin p x hx).val = (eraseFin p y hy).val := congrArg Fin.val heq
  by_cases hxl : x.val < p.val <;> by_cases hyl : y.val < p.val
  · simp only [eraseFin, if_pos hxl, if_pos hyl] at hv
    apply Fin.ext
    omega
  · simp only [eraseFin, if_pos hxl, if_neg hyl] at hv
    apply Fin.ext
    omega
  · simp only [eraseFin, if_neg hxl, if_pos hyl] at hv
    apply Fin.ext
    omega
  · simp only [eraseFin, if_neg hxl, if_neg hyl] at hv
    apply Fin.ext
    omega

/-- No injection exists from `Fin (k+1)` into `Fin k`. -/
theorem no_injective_fin_succ (k : Nat) :
    ∀ f : Fin (k + 1) → Fin k, ¬ Function.Injective f := by
  induction k with
  | zero =>
      intro f _
      have z : Fin 1 := ⟨0, by omega⟩
      exact Fin.elim0 (f z)
  | succ k ih =>
      intro f hf
      let p : Fin (k + 1) := f 0
      let g : Fin (k + 1) → Fin k := fun x =>
        eraseFin p (f x.succ) (by
          intro h
          have hidx : x.succ = 0 := hf h
          have hv := congrArg Fin.val hidx
          simp at hv)
      have hg : Function.Injective g := by
        intro x y hxy
        have hx : f x.succ ≠ p := by
          intro h
          have hidx : x.succ = 0 := hf h
          have hv := congrArg Fin.val hidx
          simp at hv
        have hy : f y.succ ≠ p := by
          intro h
          have hidx : y.succ = 0 := hf h
          have hv := congrArg Fin.val hidx
          simp at hv
        have heq := eraseFin_injective p hx hy hxy
        have hidx : x.succ = y.succ := hf heq
        apply Fin.ext
        have hv := congrArg Fin.val hidx
        simpa using hv
      exact ih g hg

theorem iterateMap_injective {α : Type} (f : α → α)
    (hf : Function.Injective f) (k : Nat) :
    Function.Injective (iterateMap f k) := by
  induction k with
  | zero =>
      intro x y h
      exact h
  | succ k ih =>
      intro x y h
      apply hf
      exact ih h

theorem iterateMap_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterateMap f (a + b) x = iterateMap f a (iterateMap f b x) := by
  induction b generalizing x with
  | zero => simp [iterateMap]
  | succ b ih =>
      have hindex : a + (b + 1) = (a + b) + 1 := by omega
      rw [hindex, iterateMap]
      exact ih (f x)

/-- An injective endomap of a type explicitly encoded in `Fin m` has a
positive return period at every point. -/
theorem finite_injective_orbit_has_period
    {α : Type} (m : Nat) (encode : α → Fin m)
    (hencode : Function.Injective encode)
    (f : α → α) (hf : Function.Injective f) (x : α) :
    ∃ k, 0 < k ∧ iterateMap f k x = x := by
  let orbit : Fin (m + 1) → Fin m := fun i => encode (iterateMap f i.val x)
  have hnot : ¬ Function.Injective orbit := no_injective_fin_succ m orbit
  have hcollision : ∃ i j, i ≠ j ∧ orbit i = orbit j := by
    apply Classical.byContradiction
    intro h
    apply hnot
    intro i j heq
    by_cases hij : i = j
    · exact hij
    · exact False.elim (h ⟨i, j, hij, heq⟩)
  obtain ⟨i, j, hij, hcodes⟩ := hcollision
  have hiter : iterateMap f i.val x = iterateMap f j.val x := hencode hcodes
  by_cases hlt : i.val < j.val
  · let k := j.val - i.val
    have hsplit : i.val + k = j.val := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    have hcancelEq := hiter
    rw [← hsplit, iterateMap_add] at hcancelEq
    have hcancel := (iterateMap_injective f hf i.val) hcancelEq
    refine ⟨k, Nat.sub_pos_of_lt hlt, ?_⟩
    exact hcancel.symm
  · have hgt : j.val < i.val := by
      have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      omega
    let k := i.val - j.val
    have hsplit : j.val + k = i.val := Nat.add_sub_of_le (Nat.le_of_lt hgt)
    have hiter' : iterateMap f j.val x = iterateMap f i.val x := hiter.symm
    rw [← hsplit, iterateMap_add] at hiter'
    have hcancel := (iterateMap_injective f hf j.val) hiter'
    refine ⟨k, Nat.sub_pos_of_lt hgt, ?_⟩
    exact hcancel.symm

end Arena.P002Foundations
end Flattened_Arena_FinitePigeonhole

-- Source: Arena.Palette
section Flattened_Arena_Palette
                          
                             

/-!
# Finite label choice outside a short band

For two labels at distance at most two, the labels at distance at least two
from both form a set with at least five elements. This module proves that
finite candidate fact using explicit `Fin` injections, without `Finset` or
large `decide` computations.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- Nat-valued edge separation for the finite palette. -/
def FarTwo (x y : Fin 10) : Prop :=
  x.val + 2 ≤ y.val ∨ y.val + 2 ≤ x.val

/-- The five-element complement of a short interval in `Fin 10`. -/
def outsideInterval (L R : Nat) (hLR : L ≤ R) (hL : L ≤ 9) (hR : R < 10)
    (hwidth : R - L + 1 ≤ 5) (i : Fin 5) : Fin 10 :=
  ⟨if i.val < L then i.val else R + 1 + (i.val - L), by
    by_cases h : i.val < L
    · simp [h]
      omega
    · simp [h]
      omega⟩

/-- The outside-interval embedding is injective. -/
theorem outsideInterval_injective (L R : Nat) (hLR : L ≤ R)
    (hL : L ≤ 9) (hR : R < 10) (hwidth : R - L + 1 ≤ 5) :
    Function.Injective (outsideInterval L R hLR hL hR hwidth) := by
  intro i j heq
  apply Fin.ext
  have hv := congrArg Fin.val heq
  by_cases hi : i.val < L <;> by_cases hj : j.val < L
  · simp [outsideInterval, hi, hj] at hv
    exact hv
  · simp [outsideInterval, hi, hj] at hv
    have hright : R < R + 1 + (j.val - L) := by omega
    omega
  · simp [outsideInterval, hi, hj] at hv
    have hright : R < R + 1 + (i.val - L) := by omega
    omega
  · simp [outsideInterval, hi, hj] at hv
    omega

/-- Five distinct candidates cannot all be covered by four forbidden labels. -/
theorem five_not_covered (xs : Fin 5 → Fin 10) (hxs : Function.Injective xs)
    (ds : Fin 4 → Fin 10) : ∃ i, ∀ j, xs i ≠ ds j := by
  classical
  apply Classical.byContradiction
  intro hnot
  have cover : ∀ i, ∃ j, xs i = ds j := by
    intro i
    apply Classical.byContradiction
    intro hno
    apply hnot
    refine ⟨i, ?_⟩
    intro j heq
    exact hno ⟨j, heq⟩
  let f : Fin 5 → Fin 4 := fun i => Classical.choose (cover i)
  have hf : Function.Injective f := by
    intro i j hij
    apply hxs
    calc
      xs i = ds (f i) := Classical.choose_spec (cover i)
      _ = ds (f j) := congrArg ds hij
      _ = xs j := (Classical.choose_spec (cover j)).symm
  exact (no_injective_fin_succ 4 f) hf

/-- Two labels at distance at most two admit a common far label that avoids
four arbitrary forbidden labels. -/
theorem palette_two_close_avoid_four (a b d0 d1 d2 d3 : Fin 10)
    (hab : a.val ≤ b.val + 2) (hba : b.val ≤ a.val + 2) :
    ∃ c : Fin 10, FarTwo c a ∧ FarTwo c b ∧
      c ≠ d0 ∧ c ≠ d1 ∧ c ≠ d2 ∧ c ≠ d3 := by
  let lo := min a.val b.val
  let hi := max a.val b.val
  have hgap : hi ≤ lo + 2 := by
    change max a.val b.val ≤ min a.val b.val + 2
    rcases Nat.le_total a.val b.val with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]
      exact hba
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]
      exact hab
  have hloA : lo ≤ a.val := by dsimp [lo]; exact Nat.min_le_left _ _
  have hloB : lo ≤ b.val := by dsimp [lo]; exact Nat.min_le_right _ _
  have hhiA : a.val ≤ hi := by dsimp [hi]; exact Nat.le_max_left _ _
  have hhiB : b.val ≤ hi := by dsimp [hi]; exact Nat.le_max_right _ _
  have hlohi : lo ≤ hi := by omega
  have hhi9 : hi ≤ 9 := by
    have ha := a.isLt
    have hb := b.isLt
    dsimp [hi]
    omega
  let L := if lo = 0 then 0 else lo - 1
  let R := if hi = 9 then 9 else hi + 1
  have hbounds : L ≤ 9 ∧ R < 10 ∧ L ≤ R := by
    have hLle9 : L ≤ 9 := by
      by_cases h0 : lo = 0
      · simp [L, h0]
      · dsimp [L]
        have hlo9 : lo ≤ 9 := Nat.le_trans hlohi hhi9
        simp [L, h0]
        omega
    have hRlt10 : R < 10 := by
      by_cases h9 : hi = 9
      · simp [R, h9]
      · dsimp [R]
        simp [R, h9]
        omega
    have hLleR : L ≤ R := by
      by_cases h0 : lo = 0 <;> by_cases h9 : hi = 9
      · simp [L, h0, R, h9] <;> omega
      · simp [L, h0, R, h9] <;> omega
      · simp [L, h0, R, h9] <;> omega
      · simp [L, h0, R, h9] <;> omega
    exact ⟨hLle9, hRlt10, hLleR⟩
  have hwidth : R - L + 1 ≤ 5 := by
    by_cases h0 : lo = 0 <;> by_cases h9 : hi = 9
    · simp [L, h0, R, h9] <;> omega
    · simp [L, h0, R, h9] <;> omega
    · simp [L, h0, R, h9] <;> omega
    · simp [L, h0, R, h9] <;> omega
  let xs : Fin 5 → Fin 10 := outsideInterval L R hbounds.2.2 hbounds.1 hbounds.2.1 hwidth
  have hxs : Function.Injective xs :=
    outsideInterval_injective L R hbounds.2.2 hbounds.1 hbounds.2.1 hwidth
  let ds : Fin 4 → Fin 10 := fun i =>
    Fin.cases d0
      (Fin.cases d1
        (Fin.cases d2
          (Fin.cases d3 (fun x => Fin.elim0 x)))) i
  obtain ⟨i, havoid⟩ := five_not_covered xs hxs ds
  have hd0 : ds 0 = d0 := by rfl
  have hd1 : ds 1 = d1 := by rfl
  have hd2 : ds 2 = d2 := by rfl
  have hd3 : ds 3 = d3 := by rfl
  have hc0 : xs i ≠ d0 := by intro h; exact havoid 0 (h.trans hd0.symm)
  have hc1 : xs i ≠ d1 := by intro h; exact havoid 1 (h.trans hd1.symm)
  have hc2 : xs i ≠ d2 := by intro h; exact havoid 2 (h.trans hd2.symm)
  have hc3 : xs i ≠ d3 := by intro h; exact havoid 3 (h.trans hd3.symm)
  have hnear : (xs i).val < L ∨ R < (xs i).val := by
    change (if i.val < L then i.val else R + 1 + (i.val - L)) < L ∨
      R < (if i.val < L then i.val else R + 1 + (i.val - L))
    by_cases hz : i.val < L
    · left
      simp [hz]
    · right
      simp [hz]
      omega
  have hfarA : FarTwo (xs i) a := by
    change (xs i).val + 2 ≤ a.val ∨ a.val + 2 ≤ (xs i).val
    rcases hnear with hlt | hgt
    · by_cases h0 : lo = 0
      · simp [L, h0] at hlt
      · have hLlo' : L + 1 = lo := by simp [L, h0]; omega
        have hstep : (xs i).val + 1 ≤ L := by omega
        have hfarlo : (xs i).val + 2 ≤ lo := by omega
        exact Or.inl (by omega)
    · by_cases h9 : hi = 9
      · have htop : (xs i).val < 10 := (xs i).isLt
        simp [R, h9] at hgt
        omega
      · have hRhi' : R = hi + 1 := by simp [R, h9]
        have hstep : hi + 2 ≤ (xs i).val := by omega
        exact Or.inr (by omega)
  have hfarB : FarTwo (xs i) b := by
    change (xs i).val + 2 ≤ b.val ∨ b.val + 2 ≤ (xs i).val
    rcases hnear with hlt | hgt
    · by_cases h0 : lo = 0
      · simp [L, h0] at hlt
      · have hLlo' : L + 1 = lo := by simp [L, h0]; omega
        have hstep : (xs i).val + 1 ≤ L := by omega
        have hfarlo : (xs i).val + 2 ≤ lo := by omega
        exact Or.inl (by omega)
    · by_cases h9 : hi = 9
      · have htop : (xs i).val < 10 := (xs i).isLt
        simp [R, h9] at hgt
        omega
      · have hRhi' : R = hi + 1 := by simp [R, h9]
        have hstep : hi + 2 ≤ (xs i).val := by omega
        exact Or.inr (by omega)
  exact ⟨xs i, hfarA, hfarB, hc0, hc1, hc2, hc3⟩

end Arena.P002Foundations
end Flattened_Arena_Palette

-- Source: Arena.ReductionInterfaces
section Flattened_Arena_ReductionInterfaces
                    

/-! Common interfaces for the local reductions, face geometry and discharging. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- An exact two-neighbor condition, independent of a particular listing. -/
def DegreeTwoAt {n : Nat} (A : Vertex n → Vertex n → Prop) (u : Vertex n) : Prop :=
  ∃ a b, a ≠ b ∧ A u a ∧ A u b ∧ ∀ w, A u w → w = a ∨ w = b

def NoAdjacentDegreeTwo {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ u v, A u v → DegreeTwoAt A u → DegreeTwoAt A v → False

def NoTwoPathDegreeTwo {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ u w v, A u w → A w v → u ≠ v → DegreeTwoAt A u → DegreeTwoAt A v → False

/-- The old labeling satisfies precisely the constraints of the induced
subgraph away from the deleted set `S`. -/
def L21Outside {n : Nat} (A : Vertex n → Vertex n → Prop) (S : Vertex n → Prop)
    (old : Vertex n → Fin 10) : Prop :=
  (∀ u v, ¬ S u → ¬ S v → A u v → FarTwo (old u) (old v)) ∧
  (∀ u w v, ¬ S u → ¬ S w → ¬ S v → A u w → A w v → u ≠ v → old u ≠ old v)

def AllProperDeletionsLabelable {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ S : Vertex n → Prop, (∃ u, S u) → ∃ old, L21Outside A S old

/-- The exact external list at a vertex, with two-edge paths measured in the
original graph (not the deletion). -/
def ExternalOK {n : Nat} (A : Vertex n → Vertex n → Prop) (S : Vertex n → Prop)
    (old : Vertex n → Fin 10) (u : Vertex n) (c : Fin 10) : Prop :=
  (∀ v, ¬ S v → A u v → FarTwo c (old v)) ∧
  (∀ w v, ¬ S v → A u w → A w v → u ≠ v → c ≠ old v)

/-- At least `k` distinct allowed palette values. -/
def PaletteChoices (k : Nat) (P : Fin 10 → Prop) : Prop :=
  ∃ labels : Fin k → Fin 10, Function.Injective labels ∧ ∀ i, P (labels i)

/-- Edge and two-step constraints of a cyclic seven-vertex boundary. -/
def SevenValid (label : Fin 7 → Fin 10) : Prop :=
  (∀ i, FarTwo (label i) (label (i + 1))) ∧ (∀ i, label i ≠ label (i + 2))

end Arena.P002Foundations
end Flattened_Arena_ReductionInterfaces

-- Source: Arena.FiniteCard
section Flattened_Arena_FiniteCard
          
                             

namespace Arena.P002Foundations

open Arena.Spec

/-- Any injection between finite initial intervals has a codomain at least as
large as its domain. -/
theorem fin_injective_le {a b : Nat} (f : Fin a → Fin b)
    (hf : Function.Injective f) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  rcases Nat.lt_or_ge b a with hba | hab
  · let g : Fin (b + 1) → Fin a := fun i =>
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hba)⟩
    have hgf : Function.Injective (fun i : Fin (b + 1) => f (g i)) := by
      intro i j h
      apply Fin.ext
      have hgj : g i = g j := hf h
      simpa [g] using congrArg Fin.val hgj
    exact no_injective_fin_succ b (fun i => f (g i)) hgf
  · exact hnot hab

/-- A surjective map out of an explicitly finite-coded type has at most as many
outputs as the domain's encoding bound. -/
theorem surjective_card_le
    {α : Type} (sourceCount : Nat)
    (hsource : HasFiniteCard α sourceCount)
    (targetCount : Nat) (f : α → Fin targetCount)
    (hsurj : ∀ i, ∃ x, f x = i) :
    targetCount ≤ sourceCount := by
  classical
  obtain ⟨encode, hencode, _hencodeSurj⟩ := hsource
  let rep : Fin targetCount → α := fun i => Classical.choose (hsurj i)
  have hrep : ∀ i, f (rep i) = i := fun i => Classical.choose_spec (hsurj i)
  let g : Fin targetCount → Fin sourceCount := fun i => encode (rep i)
  have hg : Function.Injective g := by
    intro i j hij
    have hrepEq := hencode (rep i) (rep j) hij
    have hfEq := congrArg f hrepEq
    rw [hrep i, hrep j] at hfEq
    exact hfEq
  exact fin_injective_le g hg

end Arena.P002Foundations
end Flattened_Arena_FiniteCard

-- Source: Arena.OrbitSwitch
section Flattened_Arena_OrbitSwitch
                       

/-!
# Orbit counts under a transposition of outgoing permutation edges

The first-return rotation needed for induced planar restrictions can be
analyzed by changing one edge-pair at a time. This module proves a generic
finite orbit-count bound for a swap of two images, and the exact one-orbit
merge when the two points belonged to different old orbits. It does not yet
prove the full induced-`PlaneMap` theorem.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {α γ : Type} {m n : Nat} {f g : α → α} {a b : α}

/-- A finite surjective code whose fibers are exactly forward orbits of `f`. -/
structure OrbitCode (f : α → α) (m : Nat) where
  code : α → Fin m
  onto : ∀ i, ∃ x, code x = i
  exactOrbit : ∀ x y, code x = code y ↔ ∃ k, iterateMap f k x = y

/-- Maps `f` and `g` differ by swapping the images at `a` and `b`. -/
structure SwappedAt (f g : α → α) (a b : α) : Prop where
  atA : g a = f b
  atB : g b = f a
  other : ∀ x, x ≠ a → x ≠ b → g x = f x

theorem SwappedAt.rev (s : SwappedAt f g a b) : SwappedAt g f a b :=
  ⟨s.atB.symm, s.atA.symm, fun x h k => (s.other x h k).symm⟩

theorem OrbitCode.step (c : OrbitCode f m) (x : α) : c.code (f x) = c.code x :=
  ((c.exactOrbit x (f x)).mpr ⟨1, rfl⟩).symm

/-- Any value invariant under `f` is constant on each orbit code. -/
theorem OrbitCode.const (c : OrbitCode f m) (u : α → γ)
    (hu : ∀ x, u (f x) = u x) {x y : α} (h : c.code x = c.code y) : u x = u y := by
  obtain ⟨k, rfl⟩ := (c.exactOrbit x y).mp h
  clear h
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (hu x).symm.trans (ih (x := f x))

/-- An old `f`-orbit can collapse into one `g`-orbit only when its two swapped
boundary points are already equal in the new orbit code. -/
theorem SwappedAt.collapse (s : SwappedAt f g a b)
    (c : OrbitCode f m) (d : OrbitCode g n) (u : Fin n → γ)
    (hu : u (d.code a) = u (d.code b)) {x y : α} (h : c.code x = c.code y) :
    u (d.code x) = u (d.code y) := by
  apply c.const (fun z => u (d.code z)) _ h
  intro z
  by_cases ha : z = a
  · subst z; rw [← s.atB, d.step, hu]
  by_cases hb : z = b
  · subst z; rw [← s.atA, d.step, hu]
  rw [← s.other z ha hb, d.step]

/-- Swapping two images can increase the number of forward orbits by at most
one. -/
theorem SwappedAt.count_le (s : SwappedAt f g a b)
    (c : OrbitCode f m) (d : OrbitCode g n) : n ≤ m + 1 := by
  let rep : Fin n → α := fun i => Classical.choose (d.onto i)
  have hr : ∀ i, d.code (rep i) = i := fun i => Classical.choose_spec (d.onto i)
  let u : Fin n → Fin n := fun i => if i = d.code b then d.code a else i
  have hu : u (d.code a) = u (d.code b) := by simp [u]
  let j : Fin n → Fin (m + 1) := fun i =>
    if i = d.code b then 0 else (c.code (rep i)).succ
  apply fin_injective_le j
  intro x y h
  by_cases hx : x = d.code b <;> by_cases hy : y = d.code b
  · exact hx.trans hy.symm
  · simp [j, hx, hy] at h
    exact (Fin.succ_ne_zero _ h.symm).elim
  · simp [j, hx, hy] at h
    exact (Fin.succ_ne_zero _ h).elim
  · have same : c.code (rep x) = c.code (rep y) := by simpa [j, hx, hy] using h
    have he := s.collapse c d u hu same
    rw [hr, hr] at he
    simpa [u, hx, hy] using he

/-- If the swapped points belong to different old orbits, their swap merges
exactly those two orbits, decreasing the orbit count by one. -/
theorem SwappedAt.merge (s : SwappedAt f g a b) (c : OrbitCode f m)
    (d : OrbitCode g n) (hne : c.code a ≠ c.code b) : d.code a = d.code b := by
  have aux (z : α) (hz : c.code z = c.code b)
      (k : Nat) (hk : iterateMap f k z = b) : d.code z = d.code b := by
    induction k generalizing z with
    | zero => exact congrArg d.code hk
    | succ k ih =>
      by_cases hb : z = b
      · exact congrArg d.code hb
      have ha : z ≠ a := fun he => hne ((congrArg c.code he).symm.trans hz)
      have step : d.code z = d.code (f z) := by rw [← s.other z ha hb, d.step]
      exact step.trans (ih (f z) ((c.step z).trans hz) hk)
  obtain ⟨k, hk⟩ := (c.exactOrbit (f b) b).mp (c.step b)
  exact (d.step a).symm.trans ((congrArg d.code s.atA).trans (aux (f b) (c.step b) k hk))

/-- Exact merge cardinality: if the old swapped points have distinct orbit
codes, the new orbit count is exactly one smaller. -/
theorem SwappedAt.count_merge (s : SwappedAt f g a b) (c : OrbitCode f m)
    (d : OrbitCode g n) (hne : c.code a ≠ c.code b) : n + 1 = m := by
  apply Nat.le_antisymm _ (s.rev.count_le d c)
  have hsame : ∀ x y, c.code x = c.code y → d.code x = d.code y :=
    fun _ _ h => s.collapse c d id (s.merge c d hne) h
  let rep : Fin n → α := fun i => Classical.choose (d.onto i)
  have hr : ∀ i, d.code (rep i) = i := fun i => Classical.choose_spec (d.onto i)
  let r : Fin n → α := fun i => if i = d.code b then a else rep i
  have dr : ∀ i, d.code (r i) = i := by
    intro i
    by_cases hi : i = d.code b
    · simp [r, hi, s.merge c d hne]
    · simp [r, hi, hr]
  have rn (i : Fin n) : c.code (r i) ≠ c.code b := by
    intro h
    have hi := (dr i).symm.trans (hsame (r i) b h)
    exact hne (by simpa [r, hi] using h)
  let j : Fin (n + 1) → Fin m := Fin.cases (c.code b) (fun i => c.code (r i))
  apply fin_injective_le j
  intro x y h
  cases x using Fin.cases <;> cases y using Fin.cases with
  | zero => first | rfl | exact (rn _ h).elim
  | succ k =>
    first
    | exact (rn k h.symm).elim
    | rename_i i
      exact congrArg Fin.succ ((dr i).symm.trans ((hsame (r i) (r k) h).trans (dr k)))

end Arena.P002Foundations
end Flattened_Arena_OrbitSwitch

-- Source: Arena.PartialReverse
section Flattened_Arena_PartialReverse
                        

/-!
# Partial reversal and face-permutation edge switches

This file isolates the exact local permutation update when a single edge is
activated in a partial reversal. It is the combinatorial input for applying
the orbit-count transposition results of `OrbitSwitch.lean` to an induced map.
-/

namespace Arena.P002Foundations

/-- Reverse exactly the points selected by `active`; leave all other points
fixed. -/
def partialReverse {α : Type} (rev : α → α) (active : α → Prop)
    [DecidablePred active] (x : α) : α :=
  if active x then rev x else x

theorem partialReverse_involutive {α : Type} (rev : α → α) (active : α → Prop)
    [DecidablePred active] (hinv : ∀ x, rev (rev x) = x)
    (hactive : ∀ x, active (rev x) ↔ active x) (x : α) :
    partialReverse rev active (partialReverse rev active x) = x := by
  by_cases h : active x
  · simp [partialReverse, h, hactive x, hinv x]
  · have hr : ¬ active (rev x) := fun hr => h ((hactive x).mp hr)
    simp [partialReverse, h]

theorem partialReverse_injective {α : Type} (rev : α → α) (active : α → Prop)
    [DecidablePred active] (hinv : ∀ x, rev (rev x) = x)
    (hactive : ∀ x, active (rev x) ↔ active x) :
    Function.Injective (partialReverse rev active) := by
  intro x y h
  calc
    x = partialReverse rev active (partialReverse rev active x) :=
      (partialReverse_involutive rev active hinv hactive x).symm
    _ = partialReverse rev active (partialReverse rev active y) := congrArg _ h
    _ = y := partialReverse_involutive rev active hinv hactive y

/-- Activating the reversal at a paired pair of points swaps the two outgoing
images of the resulting permutation, leaving all other images unchanged. -/
theorem partialReverse_edge_switch {α : Type} (rot rev : α → α)
    (active active' : α → Prop) [DecidablePred active] [DecidablePred active']
    (a b : α) (hab : rev a = b) (hba : rev b = a)
    (ha : ¬ active a) (hb : ¬ active b)
    (ha' : active' a) (hb' : active' b)
    (hother : ∀ x, x ≠ a → x ≠ b → (active' x ↔ active x)) :
    SwappedAt (fun x => rot (partialReverse rev active x))
      (fun x => rot (partialReverse rev active' x)) a b := by
  refine ⟨?_, ?_, ?_⟩
  · simp [partialReverse, ha', hab, hb]
  · simp [partialReverse, hb', hba, ha]
  · intro x hxa hxb
    have heq : active' x = active x := propext (hother x hxa hxb)
    simp [partialReverse, heq]

end Arena.P002Foundations
end Flattened_Arena_PartialReverse

-- Source: Arena.ComponentPeriods
section Flattened_Arena_ComponentPeriods
                             

namespace Arena.P002Foundations

open Arena.Spec

/-- The face-step map on a component has a positive return time at each dart,
using the `HasFiniteCard` encoding carried by the frozen PlaneMap. -/
theorem componentFaceStep_has_positive_period
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (m : Nat) (hfinite : HasFiniteCard (ComponentDart n A root) m)
    (d : ComponentDart n A root) :
    ∃ k, 0 < k ∧
      iterateMap (componentFaceStep hsym rot root hrotTail) k d = d := by
  obtain ⟨encode, hencode, _hsurj⟩ := hfinite
  exact finite_injective_orbit_has_period m encode hencode
    (componentFaceStep hsym rot root hrotTail)
    (componentFaceStep_injective hsym rot root hrotTail hrotInj) d

end Arena.P002Foundations
end Flattened_Arena_ComponentPeriods

-- Source: Arena.Listing
section Flattened_Arena_Listing
                 

/-!
A lightweight finite enumeration interface built from `List`, because the
frozen 1.2.0 project intentionally depends only on Lean Core/Std and this toolchain
has no generic `Fintype` or `Finset` API available here.
-/

namespace Arena.P002Foundations

open Arena.Spec

structure Listing (α : Type) where
  xs : List α
  nd : xs.Nodup
  all : ∀ x, x ∈ xs

def Listing.card {α : Type} (s : Listing α) : Nat := s.xs.length

def Listing.fin (n : Nat) : Listing (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def Listing.prod {α β : Type} (s : Listing α) (t : Listing β) : Listing (α × β) where
  xs := s.xs.flatMap fun x => t.xs.map (Prod.mk x)
  nd := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact t.nd.imp (fun h e => h (congrArg Prod.snd e))
    · apply s.nd.imp
      intro x y h a ha b hb he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact h (congrArg Prod.fst he)
  all := by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, s.all x, List.mem_map.mpr ⟨y, t.all y, rfl⟩⟩

theorem Listing.card_prod {α β : Type} (s : Listing α) (t : Listing β) :
    (s.prod t).card = s.card * t.card := by
  simp [card, prod, List.length_flatMap, List.map_const', List.sum_replicate_nat]

def Listing.sub {α : Type} (s : Listing α) (P : α → Prop) [DecidablePred P] :
    Listing {x // P x} :=
  let ys := s.xs.filter (fun x => decide (P x))
  have H : ∀ x, x ∈ ys → P x := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  { xs := ys.attachWith P H
    nd := by
      apply (List.pairwise_pmap H).mpr
      exact (s.nd.filter (fun x => decide (P x))).imp (fun h _ _ e => h (congrArg Subtype.val e))
    all := fun x => (List.mem_attachWith H x).mpr
      (List.mem_filter.mpr ⟨s.all x.val, decide_eq_true x.property⟩) }

theorem Listing.card_sub {α : Type} (s : Listing α) (P : α → Prop) [DecidablePred P] :
    (s.sub P).card = (s.xs.filter (fun x => decide (P x))).length :=
  List.length_attachWith

theorem Listing.card_bij {α β : Type} (s : Listing α) (t : Listing β)
    (f : α → β) (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) :
    s.card = t.card := by
  have nd : (s.xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact s.nd.imp (fun {x y} h e => h ((gf x).symm.trans ((congrArg g e).trans (gf y))))
  have h := (List.perm_ext_iff_of_nodup nd t.nd).mpr
    (fun y => ⟨fun _ => t.all y, fun _ => List.mem_map.mpr ⟨g y, s.all _, fg y⟩⟩)
  exact (List.length_map f).symm.trans h.length_eq

def Listing.transport {α β : Type} (s : Listing α) (f : α → β)
    (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : Listing β where
  xs := s.xs.map f
  nd := by
    apply List.pairwise_map.mpr
    exact s.nd.imp (fun {x y} h e => h ((gf x).symm.trans ((congrArg g e).trans (gf y))))
  all := by
    intro y
    exact List.mem_map.mpr ⟨g y, s.all _, fg y⟩

theorem Listing.card_transport {α β : Type} (s : Listing α) (f : α → β)
    (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) :
    (s.transport f g gf fg).card = s.card := by
  simp [card, transport]

theorem Listing.sum_fibers {α β : Type} [DecidableEq β]
    (s : Listing α) (t : Listing β) (p : α → β) :
    (t.xs.map (fun y => (s.sub (fun x => p x = y)).card)).sum = s.card := by
  let b := fun y => s.xs.filter (fun x => decide (p x = y))
  have nd : (t.xs.flatMap b).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun y _ => s.nd.filter _
    · apply t.nd.imp
      intro a c h x hx y hy e
      subst y
      exact h ((of_decide_eq_true (List.mem_filter.mp hx).2).symm.trans
        (of_decide_eq_true (List.mem_filter.mp hy).2))
  have h := (List.perm_ext_iff_of_nodup nd s.nd).mpr
    (fun x => ⟨fun _ => s.all x, fun hx =>
      List.mem_flatMap.mpr ⟨p x, t.all _, List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩⟩⟩)
  simp only [card_sub]
  exact List.length_flatMap.symm.trans h.length_eq

theorem Listing.card_toHasFiniteCard {α : Type} (s : Listing α) :
    HasFiniteCard α s.card := by
  classical
  let e : Fin s.card → α := fun i => s.xs.get ⟨i.val, by simpa [card] using i.isLt⟩
  have ei : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    have hget : s.xs[i.val]'(by simpa [card] using i.isLt) =
        s.xs[j.val]'(by simpa [card] using j.isLt) := by
      simpa [e, List.get_eq_getElem] using hij
    exact (List.Nodup.getElem_inj s.nd).mp hget
  have H (x : α) : ∃ i : Fin s.card, e i = x := by
    obtain ⟨i, hi, hx⟩ := List.getElem_of_mem (s.all x)
    refine ⟨⟨i, ?_⟩, ?_⟩
    · simpa [card] using hi
    · simpa [e, List.get_eq_getElem] using hx
  let g : α → Fin s.card := fun x => Classical.choose (H x)
  have ge : ∀ x, e (g x) = x := by
    intro x
    exact Classical.choose_spec (H x)
  have gi : Function.Injective g := by
    intro x y h
    calc
      x = e (g x) := (ge x).symm
      _ = e (g y) := congrArg e h
      _ = y := ge y
  have gs : ∀ i, ∃ x, g x = i := by
    intro i
    refine ⟨e i, ?_⟩
    apply ei
    exact ge (e i)
  exact ⟨g, gi, gs⟩

noncomputable def Listing.ofHasFiniteCard {α : Type} {m : Nat}
    (h : HasFiniteCard α m) : Listing α := by
  classical
  let encode : α → Fin m := Classical.choose h
  have hencode : Function.Injective encode := (Classical.choose_spec h).1
  have hsurj : ∀ i, ∃ x, encode x = i := (Classical.choose_spec h).2
  let rep : Fin m → α := fun i => Classical.choose (hsurj i)
  have hr : ∀ i, encode (rep i) = i := fun i => Classical.choose_spec (hsurj i)
  have hri : Function.Injective rep := by
    intro i j hij
    calc
      i = encode (rep i) := (hr i).symm
      _ = encode (rep j) := congrArg encode hij
      _ = j := hr j
  refine ⟨List.ofFn rep, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hijlt hval
    rw [List.getElem_ofFn, List.getElem_ofFn] at hval
    exact (Nat.ne_of_lt hijlt) (congrArg Fin.val (hri hval))
  · intro x
    have hrep : rep (encode x) = x := hencode (hr (encode x))
    exact List.mem_ofFn.mpr ⟨encode x, hrep⟩

theorem Listing.card_ofHasFiniteCard {α : Type} {m : Nat}
    (h : HasFiniteCard α m) : (Listing.ofHasFiniteCard h).card = m := by
  simp [Listing.ofHasFiniteCard, Listing.card, List.length_ofFn]

theorem Listing.card_eq_of_same_type {α : Type} (s t : Listing α) : s.card = t.card := by
  have hp := (List.perm_ext_iff_of_nodup s.nd t.nd).mpr
    (fun x => iff_of_true (s.all x) (t.all x))
  exact hp.length_eq

theorem hasFiniteCard_unique {α : Type} {m k : Nat}
    (hm : HasFiniteCard α m) (hk : HasFiniteCard α k) : m = k := by
  have h := Listing.card_eq_of_same_type
    (Listing.ofHasFiniteCard hm) (Listing.ofHasFiniteCard hk)
  simpa [Listing.card_ofHasFiniteCard] using h

end Arena.P002Foundations
end Flattened_Arena_Listing

-- Source: Arena.OrbitFiber
section Flattened_Arena_OrbitFiber
                             
                    

/-! Exact finite orbit and face-code fiber correspondence. -/

namespace Arena.P002Foundations

open Arena.Spec

private theorem leastNatExists {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := hs
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_gt (fun hm => hs ⟨m, hm, hp⟩)⟩

noncomputable def leastReturnPeriod {α : Type} (f : α → α)
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x) (x : α) : Nat :=
  Classical.choose (leastNatExists (returns x))

theorem leastReturnPeriod_spec {α : Type} (f : α → α)
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x) (x : α) :
    (0 < leastReturnPeriod f returns x ∧
      iterateMap f (leastReturnPeriod f returns x) x = x) ∧
    ∀ k, (0 < k ∧ iterateMap f k x = x) → leastReturnPeriod f returns x ≤ k :=
  Classical.choose_spec (leastNatExists (returns x))

theorem iterateMap_injective_of_injective {α : Type} (f : α → α)
    (hf : Function.Injective f) (i : Nat) : Function.Injective (iterateMap f i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact fun _ _ h => hf (ih h)

theorem iterateMap_mod_period {α : Type} (f : α → α)
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x) (x : α) (k : Nat) :
    iterateMap f (k % leastReturnPeriod f returns x) x = iterateMap f k x := by
  obtain ⟨⟨hp, hr⟩, _⟩ := leastReturnPeriod_spec f returns x
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < leastReturnPeriod f returns x
    · rw [Nat.mod_eq_of_lt hk]
    · have hpk := Nat.le_of_not_gt hk
      rw [Nat.mod_eq_sub_mod hpk, ih (k - leastReturnPeriod f returns x) (by omega)]
      have hshift : iterateMap f k x = iterateMap f (k - leastReturnPeriod f returns x) x := by
        calc
          iterateMap f k x = iterateMap f (k - leastReturnPeriod f returns x +
              leastReturnPeriod f returns x) x := by rw [Nat.sub_add_cancel hpk]
          _ = iterateMap f (k - leastReturnPeriod f returns x)
                (iterateMap f (leastReturnPeriod f returns x) x) := by
            rw [iterateMap_add]
          _ = iterateMap f (k - leastReturnPeriod f returns x) x := by rw [hr]
      exact hshift.symm

theorem iterateMap_ne_before_period {α : Type} (f : α → α)
    (hf : Function.Injective f)
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x) (x : α)
    {i j : Nat} (hij : i < j) (hj : j < leastReturnPeriod f returns x) :
    iterateMap f i x ≠ iterateMap f j x := by
  intro h
  have he : iterateMap f (j - i) x = x := by
    apply iterateMap_injective_of_injective f hf i
    rw [← iterateMap_add, Nat.add_sub_of_le (Nat.le_of_lt hij), h]
  have hmin := (leastReturnPeriod_spec f returns x).2 (j - i) ⟨by omega, he⟩
  omega

theorem iterateMap_fin_period_injective {α : Type} (f : α → α)
    (hf : Function.Injective f)
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x) (x : α) :
    Function.Injective (fun i : Fin (leastReturnPeriod f returns x) =>
      iterateMap f i.val x) := by
  intro i j h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
  · exact (iterateMap_ne_before_period f hf returns x hij j.isLt h).elim
  · exact hij
  · exact (iterateMap_ne_before_period f hf returns x hij i.isLt h.symm).elim

theorem leastReturnPeriod_eq_on_code_fiber {α : Type} {β : Type} {f : α → α}
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x)
    {code : α → β}
    (hcode : ∀ x y, code x = code y ↔ ∃ k, iterateMap f k x = y)
    (x y : α) (hxy : code x = code y) :
    leastReturnPeriod f returns x = leastReturnPeriod f returns y := by
  have aux : ∀ a b, code a = code b → leastReturnPeriod f returns b ≤
      leastReturnPeriod f returns a := by
    intro a b hab
    obtain ⟨k, rfl⟩ := (hcode a b).mp hab
    have hk : iterateMap f (leastReturnPeriod f returns a) (iterateMap f k a) =
        iterateMap f k a := by
      calc
        _ = iterateMap f (leastReturnPeriod f returns a + k) a := by
          rw [← iterateMap_add]
        _ = iterateMap f (k + leastReturnPeriod f returns a) a := by rw [Nat.add_comm]
        _ = iterateMap f k (iterateMap f (leastReturnPeriod f returns a) a) := by
          rw [iterateMap_add]
        _ = iterateMap f k a := by rw [(leastReturnPeriod_spec f returns a).1.2]
    exact (leastReturnPeriod_spec f returns _).2 _
      ⟨(leastReturnPeriod_spec f returns a).1.1, hk⟩
  exact Nat.le_antisymm (aux y x hxy.symm) (aux x y hxy)

/-- The orbit of `x` within one least period is exactly its orbit-equivalence class. -/
theorem orbit_window_iff {α : Type} {β : Type} {f : α → α}
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x)
    {code : α → β}
    (hcode : ∀ x y, code x = code y ↔ ∃ k, iterateMap f k x = y)
    (hf : Function.Injective f) (x y : α) :
    code y = code x ↔
      ∃ i : Fin (leastReturnPeriod f returns x), iterateMap f i.val x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (hcode x y).mp h.symm
    exact ⟨⟨k % leastReturnPeriod f returns x,
      Nat.mod_lt _ (leastReturnPeriod_spec f returns x).1.1⟩,
      (iterateMap_mod_period f returns x k).trans hk⟩
  · rintro ⟨i, hi⟩
    exact ((hcode x y).mpr ⟨i.val, hi⟩).symm

/-- An orbit-equivalence fiber has exactly the least period many elements. -/
theorem orbit_fiber_has_period_card {α : Type} {β : Type} {f : α → α}
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x)
    {code : α → β}
    (hcode : ∀ x y, code x = code y ↔ ∃ k, iterateMap f k x = y)
    (hf : Function.Injective f) (x : α) :
    HasFiniteCard {y : α // code y = code x} (leastReturnPeriod f returns x) := by
  let e : Fin (leastReturnPeriod f returns x) → {y : α // code y = code x} := fun i =>
    ⟨iterateMap f i.val x, (orbit_window_iff returns hcode hf x _).mpr ⟨i, rfl⟩⟩
  have ei : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact congrArg Fin.val
      ((iterateMap_fin_period_injective f hf returns x) (congrArg Subtype.val hij))
  have es : ∀ y, ∃ i, e i = y := by
    intro y
    obtain ⟨i, hi⟩ := (orbit_window_iff returns hcode hf x y.val).mp y.property
    exact ⟨i, Subtype.ext hi⟩
  let enc : {y : α // code y = code x} → Fin (leastReturnPeriod f returns x) :=
    fun y => Classical.choose (es y)
  have henc : ∀ y, e (enc y) = y := fun y => Classical.choose_spec (es y)
  refine ⟨enc, ?_, ?_⟩
  · intro y z hyz
    calc
      y = e (enc y) := (henc y).symm
      _ = e (enc z) := congrArg e hyz
      _ = z := henc z
  · intro i
    exact ⟨e i, ei (henc (e i))⟩

theorem orbit_fiber_cardinality_eq_period {α : Type} {β : Type} {f : α → α}
    (returns : ∀ x, ∃ k, 0 < k ∧ iterateMap f k x = x)
    {code : α → β}
    (hcode : ∀ x y, code x = code y ↔ ∃ k, iterateMap f k x = y)
    (hf : Function.Injective f) (x : α) {m : Nat}
    (hm : HasFiniteCard {y : α // code y = code x} m) :
    m = leastReturnPeriod f returns x := by
  exact hasFiniteCard_unique hm (orbit_fiber_has_period_card returns hcode hf x)

end Arena.P002Foundations
end Flattened_Arena_OrbitFiber

-- Source: Arena.FirstReturn
section Flattened_Arena_FirstReturn
                       
                       

/-!
# First-return dynamics on an invariant finite subset

If `e` embeds a subset into a finite permutation orbit, `FirstReturn` records
the first positive return of each point to the embedded subset. Its induced map
has exactly the same orbit equivalence on the subset and is itself a bijection.
This is a reusable ingredient for restricting rotation/face permutations; it
does not alone establish preservation of a `PlaneMap` Euler certificate.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {α β : Type}

/-- `q` is the first-return map of `p` to the embedded points `e β`. -/
def FirstReturn (p : α → α) (e : β → α) (q : β → β) : Prop :=
  ∀ x, ∃ n, (0 < n ∧ iterateMap p n (e x) = e (q x)) ∧
    ∀ m, 0 < m → (∃ y, iterateMap p m (e x) = e y) → n ≤ m

/-- Every finite permutation orbit admits a least positive return to an
embedded subset, yielding a first-return map on the subset. -/
theorem firstReturn_exists {p : α → α} (e : β → α)
    (period : ∀ z, ∃ k, 0 < k ∧ iterateMap p k z = z) :
    ∃ q, FirstReturn p e q := by
  have one (x : β) : ∃ y, ∃ n, (0 < n ∧ iterateMap p n (e x) = e y) ∧
      ∀ m, 0 < m → (∃ z, iterateMap p m (e x) = e z) → n ≤ m := by
    obtain ⟨n, hn, he⟩ := period (e x)
    have hit : ∃ y, iterateMap p n (e x) = e y := ⟨x, he⟩
    clear he
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : ∃ m, m < n ∧ 0 < m ∧ ∃ z, iterateMap p m (e x) = e z
      · obtain ⟨m, hm, hp, hh⟩ := h
        exact ih m hm hp hh
      · obtain ⟨y, hy⟩ := hit
        exact ⟨y, n, ⟨hn, hy⟩, fun m hp hh =>
          Nat.le_of_not_gt (fun hm => h ⟨m, hm, hp, hh⟩)⟩
  exact ⟨fun x => Classical.choose (one x), fun x => Classical.choose_spec (one x)⟩

/-- First-return dynamics preserve and reflect orbit equivalence on the
embedded subset. -/
theorem FirstReturn.orbit_iff {p : α → α} {e : β → α} {q : β → β}
    (h : FirstReturn p e q) (he : Function.Injective e) (x y : β) :
    (∃ k, iterateMap q k x = y) ↔ ∃ k, iterateMap p k (e x) = e y := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero => exact ⟨0, congrArg e hk⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih (q x) hk
      obtain ⟨n, ⟨_, hn⟩, _⟩ := h x
      exact ⟨m + n, by rw [iterateMap_add, hn, hm]⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      by_cases hz : k = 0
      · subst k
        exact ⟨0, he hk⟩
      obtain ⟨n, ⟨hp, hn⟩, hmin⟩ := h x
      have hle := hmin k (by omega) ⟨y, hk⟩
      have ht : iterateMap p (k - n) (e (q x)) = e y := by
        rw [← hn, ← iterateMap_add, Nat.sub_add_cancel hle, hk]
      obtain ⟨j, hj⟩ := ih (k - n) (by omega) (q x) ht
      exact ⟨j + 1, hj⟩

/-- The first-return map is injective when the ambient map and embedding are
injective. -/
theorem FirstReturn.inj {p : α → α} {e : β → α} {q : β → β}
    (h : FirstReturn p e q) (hp : Function.Injective p) (he : Function.Injective e) :
    Function.Injective q := by
  have cmp (x y : β) (n m : Nat)
      (hn : iterateMap p n (e x) = e (q x)) (hm : iterateMap p m (e y) = e (q y))
      (hmin : ∀ k, 0 < k → (∃ z, iterateMap p k (e x) = e z) → n ≤ k)
      (hy : 0 < m) (heq : q x = q y) : n ≤ m := by
    apply Nat.le_of_not_gt
    intro lt
    have hit : iterateMap p (n - m) (e x) = e y := by
      apply iterateMap_injective p hp m
      rw [← iterateMap_add, Nat.add_sub_of_le (Nat.le_of_lt lt), hn, hm, heq]
    have := hmin (n - m) (by omega) ⟨y, hit⟩
    omega
  intro x y heq
  obtain ⟨n, ⟨nx, hx⟩, minx⟩ := h x
  obtain ⟨m, ⟨my, hy⟩, miny⟩ := h y
  have nm := Nat.le_antisymm (cmp x y n m hx hy minx my heq)
    (cmp y x m n hy hx miny nx heq.symm)
  subst m
  exact he (iterateMap_injective p hp n (hx.trans ((congrArg e heq).trans hy.symm)))

/-- If every ambient point is periodic and the embedded subset is injective,
the first-return map is surjective. -/
theorem FirstReturn.surj {p : α → α} {e : β → α} {q : β → β}
    (h : FirstReturn p e q) (he : Function.Injective e)
    (period : ∀ z, ∃ k, 0 < k ∧ iterateMap p k z = z) :
    ∀ y, ∃ x, q x = y := by
  intro y
  obtain ⟨n, ⟨_, hn⟩, _⟩ := h y
  obtain ⟨k, _, hk⟩ := period (e y)
  have back : ∃ i, iterateMap p i (e (q y)) = e y := by
    refine ⟨k * n - n, ?_⟩
    have hmul : ∀ m, iterateMap p (k * m) (e y) = e y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, iterateMap_add, hk, ih]
    rw [← hn, ← iterateMap_add, Nat.sub_add_cancel (by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ k from by omega)), hmul]
  obtain ⟨j, hj⟩ := (h.orbit_iff he (q y) y).mpr back
  refine ⟨iterateMap q j y, ?_⟩
  exact (iterateMap_commute q q q (fun _ => rfl) j y).trans hj

end Arena.P002Foundations
end Flattened_Arena_FirstReturn

-- Source: Arena.OrbitRestriction
section Flattened_Arena_OrbitRestriction
                        
                        
                    

/-!
# Finite orbit encodings and first-return transfer

This module packages two general finite-dynamics tools for induced rotation
systems: quotient codes for finite equivalence relations, and the transfer of
first-return maps when a permutation changes only at the embedded points.
Together with `OrbitSwitch.lean`, these are ingredients for—but do not yet
constitute—a proof that an induced subgraph inherits the full `PlaneMap`
certificate.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {α β : Type} {f : α → α}

/-- A finite equivalence relation admits an exact, surjective `Fin` code. -/
theorem finite_eqv_code (s : Listing α) (R : α → α → Prop) (hr : Equivalence R) :
    ∃ m, ∃ c : α → Fin m, (∀ i, ∃ x, c x = i) ∧ (∀ x y, c x = c y ↔ R x y) := by
  classical
  let rep (x : α) := Classical.choose (show ∃ y, R x y from ⟨x, hr.refl x⟩)
  have spec (x : α) : R x (rep x) :=
    Classical.choose_spec (show ∃ y, R x y from ⟨x, hr.refl x⟩)
  have eqv (x y : α) : rep x = rep y ↔ R x y := by
    constructor
    · intro h
      have h1 := spec x
      rw [h] at h1
      exact hr.trans h1 (hr.symm (spec y))
    · intro h
      have eq : R x = R y := funext fun z => propext
        ⟨fun hx => hr.trans (hr.symm h) hx, fun hy => hr.trans h hy⟩
      unfold rep
      congr 1
  let t := s.sub (fun z => ∃ x, rep x = z)
  obtain ⟨enc, ei, es⟩ := t.card_toHasFiniteCard
  let r (x : α) : {z // ∃ y, rep y = z} := ⟨rep x, x, rfl⟩
  refine ⟨t.card, fun x => enc (r x), ?_, ?_⟩
  · intro i
    obtain ⟨⟨z, x, hx⟩, hz⟩ := es i
    exact ⟨x, (congrArg enc (show r x = ⟨z, x, hx⟩ from Subtype.ext hx)).trans hz⟩
  · intro x y
    exact ⟨fun h => (eqv x y).mp (congrArg Subtype.val (ei _ _ h)),
      fun h => congrArg enc (Subtype.ext ((eqv x y).mpr h))⟩

/-- The orbit relation of an injective map on an explicitly finite listing has
an exact finite code. -/
theorem orbitCode_exists (s : Listing α) (hf : Function.Injective f) :
    ∃ m, Nonempty (OrbitCode f m) := by
  obtain ⟨enc, ei, _⟩ := s.card_toHasFiniteCard
  have hp := finite_injective_orbit_has_period s.card enc ei f hf
  let R (x y : α) := ∃ k, iterateMap f k x = y
  have trans : ∀ {x y z}, R x y → R y z → R x z := by
    rintro x y z ⟨k, hk⟩ ⟨j, hj⟩
    exact ⟨j + k, by rw [iterateMap_add, hk, hj]⟩
  have hr : Equivalence R := by
    refine ⟨fun _ => ⟨0, rfl⟩, ?_, trans⟩
    rintro x y ⟨k, rfl⟩
    induction k generalizing x with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨p, hpos, hper⟩ := hp x
      cases p with
      | zero => omega
      | succ p => exact trans (ih (x := f x)) ⟨p, hper⟩
  obtain ⟨m, c, onto, he⟩ := finite_eqv_code s R hr
  exact ⟨m, ⟨⟨c, onto, he⟩⟩⟩

/-- Transfer a first-return map across a modification whose only changes occur
at embedded states. At the embedded state `e x`, the modified orbit takes the
same first step as the old orbit from `e (r x)`; away from the embedded subset,
both ambient maps agree. -/
theorem FirstReturn.transfer {p φ : α → α} {e : β → α} {q r : β → β}
    (h : FirstReturn p e q)
    (ha : ∀ x, φ (e x) = p (e (r x)))
    (hi : ∀ z, (¬ ∃ x, z = e x) → φ z = p z) :
    FirstReturn φ e (fun x => q (r x)) := by
  intro x
  obtain ⟨n, ⟨hp, hn⟩, hmin⟩ := h (r x)
  have hs : ∀ k, 0 < k → k ≤ n →
      iterateMap φ k (e x) = iterateMap p k (e (r x)) := by
    intro k hk hle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · subst k
        exact ha x
      have he := ih (by omega) (by omega)
      have hm : ¬ ∃ y, iterateMap p k (e (r x)) = e y := by
        intro hx
        have := hmin k (by omega) hx
        omega
      rw [Nat.add_comm k 1, iterateMap_add, iterateMap_add, he]
      exact hi _ hm
  refine ⟨n, ⟨hp, (hs n hp (Nat.le_refl _)).trans hn⟩, ?_⟩
  rintro k hk ⟨y, hy⟩
  by_cases he : k ≤ n
  · exact hmin k hk ⟨y, (hs k hk he).symm.trans hy⟩
  · omega

end Arena.P002Foundations
end Flattened_Arena_OrbitRestriction

-- Source: Arena.OrbitSwitchSplit
section Flattened_Arena_OrbitSwitchSplit
                             

/-! Exact orbit-count direction for a switched pair. -/

namespace Arena.P002Foundations

open Arena.Spec

variable {α : Type} {m n : Nat} {f g : α → α} {a b : α}

/-- If the switched points belonged to the same old orbit, they belong to
different new orbits. -/
theorem SwappedAt.split (s : SwappedAt f g a b) (hab : a ≠ b)
    (c : OrbitCode f m) (d : OrbitCode g n) (h : c.code a = c.code b) :
    d.code a ≠ d.code b := by
  let e : Bool → α := fun t => if t then b else a
  have he : Function.Injective e := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [e, Ne.symm hab]
  have per (x : α) : ∃ k, 0 < k ∧ iterateMap f k x = x := by
    obtain ⟨k, hk⟩ := (c.exactOrbit (f x) x).mp (c.step x)
    exact ⟨k + 1, Nat.succ_pos _, hk⟩
  obtain ⟨q, hq⟩ := firstReturn_exists e per
  have ht : q true = false := by
    obtain ⟨k, hk⟩ := (hq.orbit_iff he true false).mpr ((c.exactOrbit b a).mp h.symm)
    cases hqt : q true with
    | false => rfl
    | true => exact Bool.noConfusion ((iterateMap_fixed_of_fixed q true hqt k).symm.trans hk)
  have hr : FirstReturn g e (fun x => q (!x)) := by
    apply hq.transfer (r := Bool.not)
    · intro x
      cases x
      · exact s.atA
      · exact s.atB
    · exact fun z hz => s.other z (fun ha => hz ⟨false, ha⟩) (fun hb => hz ⟨true, hb⟩)
  intro hd
  obtain ⟨k, hk⟩ := (hr.orbit_iff he false true).mpr ((d.exactOrbit a b).mp hd)
  exact Bool.noConfusion ((iterateMap_fixed_of_fixed (fun x => q (!x)) false ht k).symm.trans hk)

/-- If the switched points belonged to the same old orbit, the new orbit count
is exactly one larger. -/
theorem SwappedAt.count_split (s : SwappedAt f g a b) (hab : a ≠ b)
    (c : OrbitCode f m) (d : OrbitCode g n) (h : c.code a = c.code b) :
    m + 1 = n :=
  s.rev.count_merge d c (s.split hab c d h)

/-- A transposition of two outgoing images changes finite orbit count by
exactly one, in one direction or the other. -/
theorem SwappedAt.count_change (s : SwappedAt f g a b) (hab : a ≠ b)
    (c : OrbitCode f m) (d : OrbitCode g n) : m + 1 = n ∨ n + 1 = m := by
  by_cases h : c.code a = c.code b
  · exact Or.inl (s.count_split hab c d h)
  · exact Or.inr (s.count_merge c d h)

end Arena.P002Foundations
end Flattened_Arena_OrbitSwitchSplit

-- Source: Arena.GraphBookkeeping
section Flattened_Arena_GraphBookkeeping
                        

/-!
# Component reachability bookkeeping for P002

These lemmas concern only the exact inductive reachability relation in the
frozen specification. They do not assert graph finiteness or Euler counting.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

theorem reachable_trans
    {u v w : Vertex n}
    (huv : Reachable n A u v) (hvw : Reachable n A v w) :
    Reachable n A u w := by
  induction hvw with
  | refl => exact huv
  | step hpath hedge ih => exact Reachable.step ih hedge

theorem reachable_symm
    (hsym : ∀ u v, A u v → A v u)
    {u v : Vertex n} (h : Reachable n A u v) :
    Reachable n A v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hpath hedge ih =>
      exact reachable_trans
        (Reachable.step (Reachable.refl _) (hsym _ _ hedge)) ih

theorem reachable_head_of_dart
    {root : Vertex n} (d : Dart n A)
    (hroot : Reachable n A root (tail d)) :
    Reachable n A root (head d) :=
  Reachable.step hroot d.2

def reverseDart_component_mem
    (hsym : ∀ u v, A u v → A v u)
    {root : Vertex n} (d : ComponentDart n A root) :
    ComponentDart n A root := by
  refine ⟨reverseDart hsym d.1, ?_⟩
  change Reachable n A root (head d.1)
  exact reachable_head_of_dart d.1 d.2

theorem reverseDart_component_involutive
    (hsym : ∀ u v, A u v → A v u)
    {root : Vertex n} (d : ComponentDart n A root) :
    reverseDart_component_mem hsym (reverseDart_component_mem hsym d) = d := by
  apply Subtype.ext
  exact reverseDart_involutive hsym d.1

theorem faceStep_not_backtrack_of_second_neighbor
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (rot : Dart n A → Dart n A)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (d : Dart n A) (w : Vertex n)
    (hnext : A (head d) w) (hw : w ≠ tail d) :
    FaceStep hsym rot d ≠ reverseDart hsym d := by
  let e : Dart n A := ⟨(head d, w), hnext⟩
  have htail : tail (reverseDart hsym d) = tail e := rfl
  have hne : e ≠ reverseDart hsym d := by
    intro heq
    have hheads := congrArg head heq
    have hbad : w = tail d := by simpa [e, head, tail, reverseDart] using hheads
    exact hw hbad
  exact faceStep_not_immediate_reverse_of_second_dart
    hsym rot hrotCycle d e htail hne

theorem faceStep_no_period_two_of_second_neighbor
    (hsym : ∀ u v, A u v → A v u)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (d : Dart n A) (w : Vertex n)
    (hnext : A (head d) w) (hw : w ≠ tail d) :
    iterateMap (FaceStep hsym rot) 2 d ≠ d := by
  intro hperiod
  have hperiod' : FaceStep hsym rot (FaceStep hsym rot d) = d := by
    simpa [iterateMap] using hperiod
  let e := FaceStep hsym rot d
  have heTail : tail e = head d := faceStep_tail hsym rot hrotTail d
  have heHead : head e = tail d := by
    have ht := congrArg tail hperiod'
    rw [faceStep_tail hsym rot hrotTail] at ht
    exact ht
  have erev : e = reverseDart hsym d := by
    apply Subtype.ext
    apply Prod.ext
    · exact heTail
    · exact heHead
  have hrotFix : rot (reverseDart hsym d) = reverseDart hsym d := by
    calc
      rot (reverseDart hsym d) = e := rfl
      _ = reverseDart hsym d := erev
  let second : Dart n A := ⟨(head d, w), hnext⟩
  have htail : tail (reverseDart hsym d) = tail second := rfl
  have hne : second ≠ reverseDart hsym d := by
    intro heq
    have hh := congrArg head heq
    have hbad : w = tail d := by
      simpa [second, head, tail, reverseDart] using hh
    exact hw hbad
  exact rotation_no_fixed_point_with_second_dart rot hrotCycle
    (reverseDart hsym d) second htail hne hrotFix

end Arena.P002Foundations
end Flattened_Arena_GraphBookkeeping

-- Source: Arena.PartialStep
section Flattened_Arena_PartialStep
                           
                             
                             

/-!
# Partial face-step permutations and local edge toggles

For a symmetric active graph, reverse only active darts before applying the
rotation. Toggling one previously inactive edge swaps the images of its two
darts. If its endpoints were in different active components, the new face
orbit count is exactly one smaller. This is a local permutation-count result,
not yet the complete Euler restriction theorem.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {n m : Nat} {A E : Vertex n → Vertex n → Prop}
    {hs : ∀ u v, A u v → A v u} {p : Dart n A → Dart n A}

/-- Add one undirected pair to a symmetric relation. -/
def addPair (E : Vertex n → Vertex n → Prop) (u v x y : Vertex n) : Prop :=
  E x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem addPair_symm (hE : ∀ u v, E u v → E v u) (u v : Vertex n) :
    ∀ x y, addPair E u v x y → addPair E u v y x := by
  rintro x y (h | h | h)
  · exact Or.inl (hE _ _ h)
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)

/-- Rotation after partial reversal of active darts. -/
noncomputable def partialStep (hs : ∀ u v, A u v → A v u) (p : Dart n A → Dart n A)
    (E : Vertex n → Vertex n → Prop) (d : Dart n A) : Dart n A := by
  classical
  exact p (partialReverse (reverseDart hs) (fun x => E (tail x) (head x)) d)

/-- The partial face-step permutation has finite orbit codes whenever the
rotation is injective and the active relation is symmetric. -/
theorem partialStep_code (hs : ∀ u v, A u v → A v u)
    (hp : Function.Injective p) (hE : ∀ u v, E u v → E v u) :
    ∃ m, Nonempty (OrbitCode (partialStep hs p E) m) := by
  classical
  let S : Listing (Dart n A) := ((Listing.fin n).prod (Listing.fin n)).sub
    (fun d => A d.1 d.2)
  exact orbitCode_exists S (hp.comp (partialReverse_injective (reverseDart hs)
    (fun x => E (tail x) (head x)) (reverseDart_involutive hs)
    (fun _ => ⟨hE _ _, hE _ _⟩)))

/-- Adding an undirected pair not already active swaps the two outputs at the
corresponding darts of the partial face-step permutation. -/
theorem partialStep_swapped (hs : ∀ u v, A u v → A v u) (p : Dart n A → Dart n A)
    (hE : ∀ u v, E u v → E v u) (a : Dart n A)
    (h : ¬ E (tail a) (head a)) :
    SwappedAt (partialStep hs p E)
      (partialStep hs p (addPair E (tail a) (head a))) a (reverseDart hs a) := by
  classical
  refine partialReverse_edge_switch p (reverseDart hs) (fun x => E (tail x) (head x))
    (fun x => addPair E (tail a) (head a) (tail x) (head x))
    a (reverseDart hs a) rfl (reverseDart_involutive hs a) h
    (fun hx => h (hE _ _ hx))
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_
  intro x ha hb
  constructor
  · rintro (e | e | e)
    · exact e
    · exact False.elim (ha (Subtype.ext (Prod.ext e.1 e.2)))
    · exact False.elim (hb (Subtype.ext (Prod.ext e.1 e.2)))
  · intro e
    exact Or.inl e

/-- A partial-step face orbit stays in a single component of the active graph. -/
theorem partialStep_reachable (ht : ∀ d, tail (p d) = tail d)
    (c : OrbitCode (partialStep hs p E) m) {a b : Dart n A}
    (h : c.code a = c.code b) : Reachable n E (tail a) (tail b) := by
  obtain ⟨k, rfl⟩ := (c.exactOrbit a b).mp h
  clear h
  induction k generalizing a with
  | zero => exact Reachable.refl _
  | succ k ih =>
    refine reachable_trans ?_ (ih (a := partialStep hs p E a))
    unfold partialStep
    rw [ht]
    by_cases hx : E (tail a) (head a)
    · simpa [partialReverse, hx] using (Reachable.step (Reachable.refl _) hx)
    · simp [partialReverse, hx]
      exact Reachable.refl _

/-- An edge added between two active components changes the number of
face-step orbits by exactly minus one. -/
theorem partialStep_delta (hA : Adj n A) (hp : Function.Injective p)
    (ht : ∀ d, tail (p d) = tail d) (hE : ∀ u v, E u v → E v u)
    (a : Dart n A) (off : ¬ E (tail a) (head a)) :
    ∃ i j, Nonempty (OrbitCode (partialStep hA.1 p E) i) ∧
      Nonempty (OrbitCode (partialStep hA.1 p (addPair E (tail a) (head a))) j) ∧
      (i + 1 = j ∨ j + 1 = i) ∧
      (¬ Reachable n E (tail a) (head a) → j + 1 = i) := by
  obtain ⟨i, ⟨c⟩⟩ := partialStep_code hA.1 hp hE
  obtain ⟨j, ⟨d⟩⟩ := partialStep_code hA.1 hp
    (addPair_symm hE (tail a) (head a))
  have s := partialStep_swapped hA.1 p hE a off
  have ne : a ≠ reverseDart hA.1 a := by
    intro he
    have eq : tail a = head a := congrArg tail he
    have edge : A (tail a) (head a) := a.2
    rw [eq] at edge
    exact hA.2 _ edge
  exact ⟨i, j, ⟨c⟩, ⟨d⟩, s.count_change ne c d,
    fun hn => s.count_merge c d (fun h => hn (partialStep_reachable ht c h))⟩

end Arena.P002Foundations
end Flattened_Arena_PartialStep

-- Source: Arena.FiniteIncidence
section Flattened_Arena_FiniteIncidence
                       
                             

/-! Exact finite incidence counts for one PlaneMap component. -/

namespace Arena.P002Foundations

open Arena.Spec

noncomputable section

/-- All vertices reachable from a fixed root, with a finite listing. -/
def componentVertexListing {n : Nat} {A : Vertex n → Vertex n → Prop} (root : Vertex n) :
    Listing (ComponentVertices n A root) := by
  classical
  exact (Listing.fin n).sub (fun v => Reachable n A root v)

/-- All component darts, enumerated by ordered pairs and transported to the
nested `Dart` subtype used by the frozen specification. -/
def componentDartListing {n : Nat} {A : Vertex n → Vertex n → Prop} (root : Vertex n) :
    Listing (ComponentDart n A root) := by
  classical
  let pairs := (Listing.fin n).prod (Listing.fin n)
  let src := pairs.sub (fun p => A p.1 p.2 ∧ Reachable n A root p.1)
  let toDart : {p : Vertex n × Vertex n // A p.1 p.2 ∧ Reachable n A root p.1} →
      ComponentDart n A root := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  let fromDart : ComponentDart n A root →
      {p : Vertex n × Vertex n // A p.1 p.2 ∧ Reachable n A root p.1} :=
    fun d => ⟨d.val.val, ⟨d.val.property, d.property⟩⟩
  have hleft : ∀ p, fromDart (toDart p) = p := by intro p; apply Subtype.ext; rfl
  have hright : ∀ d, toDart (fromDart d) = d := by intro d; apply Subtype.ext; rfl
  exact src.transport toDart fromDart hleft hright

/-- Canonical increasing-endpoint component edges, exactly as in `Spec`. -/
def componentEdgeListing {n : Nat} {A : Vertex n → Vertex n → Prop} (root : Vertex n) :
    Listing (ComponentEdge n A root) := by
  classical
  exact ((Listing.fin n).prod (Listing.fin n)).sub
    (fun e => e.1.val < e.2.val ∧ A e.1 e.2 ∧ Reachable n A root e.1)

/-- The list of all ambient neighbors of a component vertex. -/
def componentNeighborListing {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (v : ComponentVertices n A root) : Listing {w : Vertex n // A v.val w} := by
  classical
  exact (Listing.fin n).sub (fun w => A v.val w)

/-- Degree is the cardinality of the finite neighbor set. -/
def componentDegree {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (v : ComponentVertices n A root) : Nat :=
  (componentNeighborListing v).card

/-- A finite-list sum over an arbitrary finite listing. -/
def listingSum {α : Type} (s : Listing α) (f : α → Nat) : Nat := (s.xs.map f).sum

theorem componentDart_hasFiniteCard {n : Nat} {A : Vertex n → Vertex n → Prop}
    (root : Vertex n) :
    HasFiniteCard (ComponentDart n A root) (componentDartListing (n := n) (A := A) root).card :=
  Listing.card_toHasFiniteCard (componentDartListing (n := n) (A := A) root)

theorem componentVertex_hasFiniteCard {n : Nat} {A : Vertex n → Vertex n → Prop}
    (root : Vertex n) :
    HasFiniteCard (ComponentVertices n A root) (componentVertexListing (n := n) (A := A) root).card :=
  Listing.card_toHasFiniteCard (componentVertexListing (n := n) (A := A) root)

theorem componentEdge_hasFiniteCard {n : Nat} {A : Vertex n → Vertex n → Prop}
    (root : Vertex n) :
    HasFiniteCard (ComponentEdge n A root) (componentEdgeListing (n := n) (A := A) root).card :=
  Listing.card_toHasFiniteCard (componentEdgeListing (n := n) (A := A) root)

private def faceOrientations : Listing (Fin 2) := Listing.fin 2

theorem component_dart_card_eq_two_mul_edge_card
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u) :
    (componentDartListing (n := n) (A := A) root).card =
      2 * (componentEdgeListing (n := n) (A := A) root).card := by
  let encode : ComponentDart n A root → ComponentEdge n A root × Fin 2 := fun d =>
    let x := tail d.val
    let y := head d.val
    if h : x.val < y.val then
      (⟨(x, y), h, d.val.property, d.property⟩, 0)
    else
      have hne : y ≠ x := by
        intro heq
        have hloop : A x x := by
          have hxy : A x y := d.val.2
          rw [heq] at hxy
          exact hxy
        exact hirrefl x hloop
      (⟨(y, x), Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (Fin.val_ne_of_ne hne),
        hsym _ _ d.val.property, Reachable.step d.property d.val.property⟩, 1)
  let decode : ComponentEdge n A root × Fin 2 → ComponentDart n A root := fun b =>
    let e := b.1
    if b.2 = 0 then
      ⟨⟨e.val, e.property.2.1⟩, e.property.2.2⟩
    else
      ⟨⟨(e.val.2, e.val.1), hsym _ _ e.property.2.1⟩,
        Reachable.step e.property.2.2 e.property.2.1⟩
  have hd : ∀ d, decode (encode d) = d := by
    intro d
    dsimp [encode]
    split <;> rfl
  have he : ∀ b, encode (decode b) = b := by
    intro b
    rcases b with ⟨e, i⟩
    rcases e with ⟨⟨u, v⟩, huvlt, huv, hreach⟩
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp [encode, decode, tail, head, huvlt]
    · have hrev : ¬ v.val < u.val := Nat.lt_asymm huvlt
      simp [encode, decode, tail, head, hrev]
  have hcard := Listing.card_bij (componentDartListing (n := n) (A := A) root)
      ((componentEdgeListing (n := n) (A := A) root).prod faceOrientations) encode decode hd he
  rw [Listing.card_prod] at hcard
  change (componentDartListing root).card = (componentEdgeListing root).card * 2 at hcard
  omega

theorem component_dart_card_eq_two_mul_plane_edgeCount
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hsym : ∀ u v, A u v → A v u) (hirrefl : ∀ u, ¬ A u u)
    (edgeCount : Nat)
    (hedges : HasFiniteCard (ComponentEdge n A root) edgeCount) :
    (componentDartListing (n := n) (A := A) root).card = 2 * edgeCount := by
  have hcard := component_dart_card_eq_two_mul_edge_card
    (root := root) hsym hirrefl
  have huniq := Listing.card_eq_of_same_type
    (componentEdgeListing (n := n) (A := A) root)
    (Listing.ofHasFiniteCard hedges)
  rw [Listing.card_ofHasFiniteCard] at huniq
  omega

theorem component_dart_card_eq_two_mul_edgeCount
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hsym : ∀ u v, A u v → A v u)
    (hirrefl : ∀ u, ¬ A u u)
    (hmap : PlaneMap n A hsym)
    (hroot : ∃ v, A root v) :
    ∃ (vertexCount edgeCount faceCount : Nat),
      HasFiniteCard (ComponentVertices n A root) vertexCount ∧
      HasFiniteCard (ComponentEdge n A root) edgeCount ∧
      (componentDartListing (n := n) (A := A) root).card = 2 * edgeCount := by
  obtain ⟨rot, _, _, _, _, hcomponents⟩ := hmap
  obtain ⟨vertexCount, edgeCount, faceCount, hvertices, hedges, hfaces, heuler⟩ :=
    hcomponents root hroot
  exact ⟨vertexCount, edgeCount, faceCount, hvertices, hedges,
    component_dart_card_eq_two_mul_plane_edgeCount hsym hirrefl edgeCount hedges⟩

theorem componentFaceReturns
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (x : ComponentDart n A root) :
    ∃ k, 0 < k ∧ iterateMap (componentFaceStep hsym rot root hrotTail) k x = x :=
  componentFaceStep_has_positive_period hsym rot root hrotTail hrotInj
    (componentDartListing (n := n) (A := A) root).card
    (componentDart_hasFiniteCard (n := n) (A := A) root) x

noncomputable def componentFacePeriod
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (x : ComponentDart n A root) : Nat :=
  leastReturnPeriod (componentFaceStep hsym rot root hrotTail)
    (componentFaceReturns hsym rot root hrotTail hrotInj) x

theorem component_faceCode_fiber_iff_orbit_window
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (x y : ComponentDart n A root) :
    faceCode y = faceCode x ↔
      ∃ i : Fin (componentFacePeriod hsym rot root hrotTail hrotInj x),
        iterateMap (componentFaceStep hsym rot root hrotTail) i.val x = y := by
  have hstep : Function.Injective (componentFaceStep hsym rot root hrotTail) :=
    componentFaceStep_injective hsym rot root hrotTail hrotInj
  have hcode' : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (componentFaceStep hsym rot root hrotTail) k d = e := by
    intro d e
    rw [faceCode_orbit_iff_component_orbit hsym rot root hrotTail faceCode
      hcode d e]
  exact orbit_window_iff (componentFaceReturns hsym rot root hrotTail hrotInj)
    hcode' hstep x y

theorem component_faceCode_fiber_cardinality
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (x : ComponentDart n A root) :
    HasFiniteCard {y : ComponentDart n A root // faceCode y = faceCode x}
      (componentFacePeriod hsym rot root hrotTail hrotInj x) := by
  have hstep : Function.Injective (componentFaceStep hsym rot root hrotTail) :=
    componentFaceStep_injective hsym rot root hrotTail hrotInj
  have hcode' : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (componentFaceStep hsym rot root hrotTail) k d = e := by
    intro d e
    rw [faceCode_orbit_iff_component_orbit hsym rot root hrotTail faceCode
      hcode d e]
  exact orbit_fiber_has_period_card
    (componentFaceReturns hsym rot root hrotTail hrotInj) hcode' hstep x

def componentFaceBoundaryLength {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (faceCount : Nat)
    (faceCode : ComponentDart n A root → Fin faceCount) (i : Fin faceCount) : Nat := by
  classical
  exact ((componentDartListing (n := n) (A := A) root).sub (fun d => faceCode d = i)).card

theorem component_faceCode_boundary_length_eq_period
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u)
    (rot : Dart n A → Dart n A) (root : Vertex n)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)
    (i : Fin faceCount) (d : ComponentDart n A root) (hdi : faceCode d = i) :
    componentFaceBoundaryLength faceCount faceCode i =
      componentFacePeriod hsym rot root hrotTail hrotInj d := by
  have hsub : HasFiniteCard
      {e : ComponentDart n A root // faceCode e = i}
      (componentFaceBoundaryLength faceCount faceCode i) :=
    Listing.card_toHasFiniteCard
      ((componentDartListing (n := n) (A := A) root).sub (fun e => faceCode e = i))
  have hperiod : HasFiniteCard
      {e : ComponentDart n A root // faceCode e = faceCode d}
      (componentFacePeriod hsym rot root hrotTail hrotInj d) :=
    component_faceCode_fiber_cardinality hsym rot root hrotTail hrotInj
      faceCount faceCode hcode d
  let toEq : {e : ComponentDart n A root // faceCode e = i} →
      {e : ComponentDart n A root // faceCode e = faceCode d} := fun e =>
    ⟨e.val, e.property.trans hdi.symm⟩
  let fromEq : {e : ComponentDart n A root // faceCode e = faceCode d} →
      {e : ComponentDart n A root // faceCode e = i} := fun e =>
    ⟨e.val, e.property.trans hdi⟩
  have hleft : ∀ e, fromEq (toEq e) = e := by intro e; apply Subtype.ext; rfl
  have hright : ∀ e, toEq (fromEq e) = e := by intro e; apply Subtype.ext; rfl
  have hcard : componentFaceBoundaryLength faceCount faceCode i =
      componentFacePeriod hsym rot root hrotTail hrotInj d := by
    calc
      componentFaceBoundaryLength faceCount faceCode i =
          (Listing.ofHasFiniteCard hsub).card := by
            simpa [componentFaceBoundaryLength] using
              (Listing.card_ofHasFiniteCard hsub).symm
      _ = (Listing.ofHasFiniteCard hperiod).card :=
        Listing.card_bij (Listing.ofHasFiniteCard hsub) (Listing.ofHasFiniteCard hperiod)
          toEq fromEq hleft hright
      _ = componentFacePeriod hsym rot root hrotTail hrotInj d :=
        Listing.card_ofHasFiniteCard hperiod
  simpa using hcard

theorem component_face_boundary_sum_eq_dart_card
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount) :
    listingSum (Listing.fin faceCount) (componentFaceBoundaryLength faceCount faceCode) =
      (componentDartListing (n := n) (A := A) root).card := by
  unfold listingSum componentFaceBoundaryLength
  classical
  exact Listing.sum_fibers (componentDartListing root) (Listing.fin faceCount) faceCode

theorem component_degree_sum_eq_dart_card
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n} :
    listingSum (componentVertexListing (n := n) (A := A) root)
      (componentDegree (n := n) (A := A)) =
      (componentDartListing (n := n) (A := A) root).card := by
  unfold listingSum
  classical
  let dart := componentDartListing (n := n) (A := A) root
  let vertex := componentVertexListing (n := n) (A := A) root
  let src : ComponentDart n A root → ComponentVertices n A root :=
    fun d => ⟨tail d.val, d.property⟩
  have hfiber := Listing.sum_fibers dart vertex
    src
  have hdegree : ∀ v : ComponentVertices n A root,
      componentDegree (n := n) (A := A) (root := root) v =
        (dart.sub (fun d => src d = v)).card := by
    intro v
    let toOut : {w : Vertex n // A v.val w} →
        {d : ComponentDart n A root // src d = v} := fun w =>
      ⟨⟨⟨(v.val, w.val), w.property⟩, v.property⟩, by apply Subtype.ext; rfl⟩
    let toNb : {d : ComponentDart n A root // src d = v} →
        {w : Vertex n // A v.val w} := fun d =>
      ⟨head d.val.val, by
        have ht : tail d.val.val = v.val := congrArg Subtype.val d.property
        rw [← ht]
        exact d.val.val.property⟩
    have hn : ∀ w, toNb (toOut w) = w := by intro w; apply Subtype.ext; rfl
    have hd : ∀ d, toOut (toNb d) = d := by
      intro d
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      have ht : tail d.val.val = v.val := congrArg Subtype.val d.property
      exact Prod.ext ht.symm rfl
    exact Listing.card_bij (componentNeighborListing (root := root) v)
      (dart.sub (fun d => src d = v))
      toOut toNb hn hd
  have hmap : vertex.xs.map (fun v => componentDegree v) =
      vertex.xs.map (fun v => (dart.sub (fun d => src d = v)).card) := by
    apply List.map_congr_left
    intro v hv
    exact hdegree v
  rw [hmap]
  simpa [dart, vertex, src] using hfiber

theorem component_degree_sum_eq_twice_edge_count
    {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hsym : ∀ u v, A u v → A v u) (hirrefl : ∀ u, ¬ A u u)
    (edgeCount : Nat)
    (hedges : HasFiniteCard (ComponentEdge n A root) edgeCount) :
    listingSum (componentVertexListing (n := n) (A := A) root)
      (componentDegree (n := n) (A := A)) = 2 * edgeCount := by
  rw [component_degree_sum_eq_dart_card]
  exact component_dart_card_eq_two_mul_plane_edgeCount hsym hirrefl edgeCount hedges

/-- The incidence count specialized to the exact certificate supplied by
`PlaneMap`; irreflexivity is inherited from `Adj`. -/
theorem planeMap_component_degree_sum
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hadj : Adj n A) (hmap : PlaneMap n A hadj.1)
    (root : Vertex n) (hroot : ∃ v, A root v) :
    ∃ (vertexCount edgeCount faceCount : Nat),
      HasFiniteCard (ComponentVertices n A root) vertexCount ∧
      HasFiniteCard (ComponentEdge n A root) edgeCount ∧
      listingSum (componentVertexListing (n := n) (A := A) root)
        (componentDegree (n := n) (A := A)) = 2 * edgeCount := by
  obtain ⟨rot, _, _, _, _, hcomponents⟩ := hmap
  obtain ⟨vertexCount, edgeCount, faceCount, hvertices, hedges, _hfaces, _heuler⟩ :=
    hcomponents root hroot
  exact ⟨vertexCount, edgeCount, faceCount, hvertices, hedges,
    component_degree_sum_eq_twice_edge_count hadj.1 hadj.2 edgeCount hedges⟩

/-- The exact face partition encoded by a PlaneMap is an exhaustive finite
partition of the component darts, so its total boundary length equals the dart
count. -/
theorem planeMap_component_face_boundary_sum
    {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hadj : Adj n A) (hmap : PlaneMap n A hadj.1)
    (root : Vertex n) (hroot : ∃ v, A root v) :
    ∃ faceCount : Nat,
      ∃ faceCode : ComponentDart n A root → Fin faceCount,
        (∀ i, ∃ d, faceCode d = i) ∧
        listingSum (Listing.fin faceCount)
          (componentFaceBoundaryLength faceCount faceCode) =
          (componentDartListing (n := n) (A := A) root).card := by
  obtain ⟨rot, _, _, _, _, hcomponents⟩ := hmap
  obtain ⟨vertexCount, edgeCount, faceCount, _hvertices, _hedges,
      ⟨faceCode, hcover, _hcode⟩, _heuler⟩ := hcomponents root hroot
  exact ⟨faceCount, faceCode, hcover,
    component_face_boundary_sum_eq_dart_card faceCount faceCode⟩

end

end Arena.P002Foundations
end Flattened_Arena_FiniteIncidence

-- Source: Arena.GraphDegreeMilestones
section Flattened_Arena_GraphDegreeMilestones
                    

/-!
# Next graph-bookkeeping milestone statements

This stage formalizes the ambient neighbor set using the Core/Std `Listing`
interface available in the pinned Lean 4.37.1 environment (rather than relying on
Fintype/Finset). The statements are placed before the proof module.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- The duplicate-free finite listing of all neighbors of an ambient vertex. -/
noncomputable def ambientNeighborListing {n : Nat} (A : Vertex n → Vertex n → Prop) (v : Vertex n) :
    Listing {w : Vertex n // A v w} := by
  classical
  exact (Listing.fin n).sub (fun w => A v w)

/-- Milestone statement: every subcubic vertex has at most three neighbors. -/
def subcubicNeighborCardBoundStatement {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ hsub : Subcubic n A, ∀ v : Vertex n,
    (ambientNeighborListing A v).card ≤ 3

/-- Exact local exclusion needed for the cardinality bound. -/
def subcubicFourNeighborExclusionStatement {n : Nat}
    (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ hsub : Subcubic n A, ∀ v a b c d : Vertex n,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    A v a → A v b → A v c → A v d → False

end Arena.P002Foundations
end Flattened_Arena_GraphDegreeMilestones

-- Source: Arena.ComponentBookkeepingMilestones
section Flattened_Arena_ComponentBookkeepingMilestones
                            
                                  
                             

/-!
# Component bookkeeping milestone statements

The next stage makes connected-component membership and endpoint closure
explicit, and exposes a two-sided finite reindexing (not an assumed Fintype).
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- A root-reachable vertex is exactly a vertex reachable from any chosen member
of that same root component, provided the latter is root-reachable. -/
def root_component_membership_statement {n : Nat}
    (A : Vertex n → Vertex n → Prop) (root u v : Vertex n) : Prop :=
  ∀ hsym : ∀ x y, A x y → A y x,
    Reachable n A root u →
      (Reachable n A root v ↔ Reachable n A u v)

/-- Each endpoint of a canonical component edge belongs to the component. -/
def component_edge_endpoint_closure_statement {n : Nat}
    (A : Vertex n → Vertex n → Prop) (root : Vertex n) : Prop :=
  ∀ hsym : ∀ x y, A x y → A y x, ∀ e : ComponentEdge n A root,
    Reachable n A root e.val.1 ∧ Reachable n A root e.val.2

/-- A finite listing yields maps to and from an initial interval that are exact
inverses in both directions. -/
def listing_reindex_statement {α : Type} (s : Listing α) : Prop :=
  ∃ encode : α → Fin s.card, ∃ decode : Fin s.card → α,
    (∀ x, decode (encode x) = x) ∧ (∀ i, encode (decode i) = i)

/-- The concrete component vertex subtype can be reindexed into `Fin k` for its
explicit listing cardinality. -/
def component_vertex_reindex_statement {n : Nat}
    (A : Vertex n → Vertex n → Prop) (root : Vertex n) : Prop :=
  listing_reindex_statement (componentVertexListing (n := n) (A := A) root)

end Arena.P002Foundations
end Flattened_Arena_ComponentBookkeepingMilestones

-- Source: Arena.ComponentBookkeeping
section Flattened_Arena_ComponentBookkeeping
                                           

/-! Exact reachability, component-edge endpoint, and finite reindexing facts. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- Reachability within the root component is independent of which component
vertex is used as the starting point. -/
theorem root_component_membership_iff {n : Nat}
    (A : Vertex n → Vertex n → Prop) (hsym : ∀ x y, A x y → A y x)
    (root u v : Vertex n) (hu : Reachable n A root u) :
    Reachable n A root v ↔ Reachable n A u v := by
  constructor
  · intro hv
    exact reachable_trans (reachable_symm hsym hu) hv
  · intro huv
    exact reachable_trans hu huv

/-- Both endpoints of a canonical component edge lie in that component. -/
theorem component_edge_endpoints_reachable {n : Nat}
    (A : Vertex n → Vertex n → Prop) (hsym : ∀ x y, A x y → A y x)
    (root : Vertex n) (e : ComponentEdge n A root) :
    Reachable n A root e.val.1 ∧ Reachable n A root e.val.2 := by
  refine ⟨e.property.2.2, ?_⟩
  exact Reachable.step e.property.2.2 e.property.2.1

/-- Any explicit listing can be reindexed by `Fin card` with inverse maps.
This also packages the map information needed for smaller-subgraph inductions. -/
theorem listing_reindex {α : Type} (s : Listing α) :
    ∃ encode : α → Fin s.card, ∃ decode : Fin s.card → α,
      (∀ x, decode (encode x) = x) ∧ (∀ i, encode (decode i) = i) := by
  classical
  have H (x : α) : ∃ i : Fin s.card, s.xs.get i = x := by
    obtain ⟨i, hi, hx⟩ := List.getElem_of_mem (s.all x)
    refine ⟨⟨i, ?_⟩, ?_⟩
    · simpa [Listing.card] using hi
    · exact hx
  let enc : α → Fin s.card := fun x => Classical.choose (H x)
  let dec : Fin s.card → α := fun i => s.xs.get i
  have hleft : ∀ x, dec (enc x) = x := by
    intro x
    exact Classical.choose_spec (H x)
  have hdec : Function.Injective dec := by
    intro i j hij
    apply Fin.ext
    change s.xs[i.val]'(by simpa [Listing.card] using i.isLt) =
        s.xs[j.val]'(by simpa [Listing.card] using j.isLt) at hij
    exact (List.Nodup.getElem_inj s.nd).mp hij
  have hright : ∀ i, enc (dec i) = i := by
    intro i
    apply hdec
    exact hleft (dec i)
  exact ⟨enc, dec, hleft, hright⟩

theorem component_vertex_reindex {n : Nat}
    (A : Vertex n → Vertex n → Prop) (root : Vertex n) :
    ∃ encode : ComponentVertices n A root →
        Fin (componentVertexListing (n := n) (A := A) root).card,
      ∃ decode : Fin (componentVertexListing (n := n) (A := A) root).card →
        ComponentVertices n A root,
      (∀ x, decode (encode x) = x) ∧ (∀ i, encode (decode i) = i) :=
  listing_reindex (componentVertexListing (n := n) (A := A) root)

theorem component_bookkeeping_milestones {n : Nat}
    (A : Vertex n → Vertex n → Prop) (root u v : Vertex n)
    (hsym : ∀ x y, A x y → A y x)
    (hu : Reachable n A root u) :
    root_component_membership_statement A root u v ∧
      component_edge_endpoint_closure_statement A root := by
  constructor
  · intro _ hrootv
    exact root_component_membership_iff A hsym root u v hu
  · intro _ e
    exact component_edge_endpoints_reachable A hsym root e

end Arena.P002Foundations
end Flattened_Arena_ComponentBookkeeping

-- Source: Arena.FiniteClassMerge
section Flattened_Arena_FiniteClassMerge
                             

/-!
# Exact finite count for merging two equivalence classes

This abstract lemma is intended for connected-component counts after adding an
edge. It assumes the new equivalence relation is exactly the old relation with
the two classes of `a` and `b` identified.
-/

namespace Arena.P002Foundations

variable {α : Type} {R S : α → α → Prop} {a b : α} {m n : Nat}

/-- A finite surjective code whose fibers are exactly relation `R`. -/
structure FiniteCode (R : α → α → Prop) (k : Nat) where
  code : α → Fin k
  onto : ∀ i, ∃ x, code x = i
  exact : ∀ x y, code x = code y ↔ R x y

/-- Every finite equivalence relation has a finite exact code. -/
theorem finiteCode_exists (listing : Listing α) (hR : Equivalence R) :
    ∃ k, Nonempty (FiniteCode R k) := by
  obtain ⟨k, code, onto, exact⟩ := finite_eqv_code listing R hR
  exact ⟨k, ⟨⟨code, onto, exact⟩⟩⟩

/-- Exact coalescing of the `R`-classes of `a` and `b` into one `S`-class. -/
def MergeEquiv : Prop :=
  ∀ x y, S x y ↔ R x y ∨ (R x a ∧ R y b) ∨ (R x b ∧ R y a)

/-- If an equivalence relation on a finite set is obtained by joining two
distinct classes of another equivalence relation, its class count decreases
exactly by one. -/
theorem finite_class_count_merge
    (hR : Equivalence R)
    (hmerge : MergeEquiv (R := R) (S := S) (a := a) (b := b))
    (hab : ¬ R a b)
    (c : FiniteCode R m) (d : FiniteCode S n) : n + 1 = m := by
  classical
  have habS : S a b := (hmerge a b).2 (Or.inr (Or.inl ⟨hR.refl a, hR.refl b⟩))
  have hdab : d.code a = d.code b := (d.exact a b).2 habS
  let repR : Fin m → α := fun i => Classical.choose (c.onto i)
  have repRc : ∀ i, c.code (repR i) = i := fun i => Classical.choose_spec (c.onto i)
  let repS : Fin n → α := fun i => Classical.choose (d.onto i)
  have repSd : ∀ i, d.code (repS i) = i := fun i => Classical.choose_spec (d.onto i)
  let r : Fin n → α := fun i => if i = d.code b then a else repS i
  have rd : ∀ i, d.code (r i) = i := by
    intro i
    by_cases hi : i = d.code b
    · simp [r, hi, hdab]
    · simp [r, hi, repSd]
  have rcb : ∀ i, c.code (r i) ≠ c.code b := by
    intro i
    by_cases hi : i = d.code b
    · simp [r, hi]
      intro hcode
      exact hab ((c.exact a b).mp hcode)
    · intro heq
      have hrb : R (r i) b := (c.exact (r i) b).mp heq
      have hsb : S (r i) b := (hmerge (r i) b).2 (Or.inl hrb)
      have hdi : d.code (r i) = d.code b := (d.exact (r i) b).2 hsb
      rw [rd i] at hdi
      exact hi hdi
  let j : Fin (n + 1) → Fin m := Fin.cases (c.code b) (fun i => c.code (r i))
  have hj : Function.Injective j := by
    intro x y heq
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ j => exact (rcb j heq.symm).elim
    | succ i =>
      cases y using Fin.cases with
      | zero => exact (rcb i heq).elim
      | succ k =>
        have hRik : R (r i) (r k) := (c.exact (r i) (r k)).mp heq
        have hSik : S (r i) (r k) := (hmerge (r i) (r k)).2 (Or.inl hRik)
        have hcode : d.code (r i) = d.code (r k) := (d.exact (r i) (r k)).2 hSik
        rw [rd i, rd k] at hcode
        exact congrArg Fin.succ hcode
  have lower : n + 1 ≤ m := fin_injective_le j hj
  let u : Fin m → Fin (n + 1) := fun i =>
    if i = c.code b then 0 else (d.code (repR i)).succ
  have hu : Function.Injective u := by
    intro i k heq
    by_cases hi : i = c.code b <;> by_cases hk : k = c.code b
    · exact hi.trans hk.symm
    · simp [u, hi, hk] at heq
      exact (Fin.succ_ne_zero _ heq.symm).elim
    · simp [u, hi, hk] at heq
      exact (Fin.succ_ne_zero _ heq).elim
    · have hdrep : d.code (repR i) = d.code (repR k) := by
        simpa [u, hi, hk] using heq
      have hSik : S (repR i) (repR k) := (d.exact (repR i) (repR k)).mp hdrep
      rcases (hmerge (repR i) (repR k)).mp hSik with hR | hcross | hcross
      · have hcode := (c.exact (repR i) (repR k)).2 hR
        rw [repRc i, repRc k] at hcode
        exact hcode
      · have hkb : R (repR k) b := hcross.2
        have : c.code (repR k) = c.code b := (c.exact (repR k) b).2 hkb
        exact (hk ((repRc k).symm.trans this)).elim
      · have hib : R (repR i) b := hcross.1
        have : c.code (repR i) = c.code b := (c.exact (repR i) b).2 hib
        exact (hi ((repRc i).symm.trans this)).elim
  have upper : m ≤ n + 1 := fin_injective_le u hu
  omega

end Arena.P002Foundations
end Flattened_Arena_FiniteClassMerge

-- Source: Arena.ComponentMerge
section Flattened_Arena_ComponentMerge
                        
                                 
                             

/-!
# Connected-component equivalence after one edge insertion

Adding one undirected edge to a symmetric graph merges exactly the two old
reachability classes of its endpoints. This relation-level statement supplies
the hypothesis needed by `finite_class_count_merge` for component counts.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- The old-component equivalence relation after identifying the components of
`a` and `b`. -/
def mergedReach {n : Nat} (E : Vertex n → Vertex n → Prop)
    (a b x y : Vertex n) : Prop :=
  Reachable n E x y ∨
    (Reachable n E x a ∧ Reachable n E y b) ∨
    (Reachable n E x b ∧ Reachable n E y a)

private theorem mergedReach_trans {n : Nat} (E : Vertex n → Vertex n → Prop)
    (hE : ∀ x y, E x y → E y x) {a b x y z : Vertex n}
    (hxy : mergedReach E a b x y) (hyz : mergedReach E a b y z) :
    mergedReach E a b x z := by
  rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · rcases hyz with hyz | ⟨hya, hzb⟩ | ⟨hyb, hza⟩
    · exact Or.inl (reachable_trans hxy hyz)
    · exact Or.inr (Or.inl ⟨reachable_trans hxy hya, hzb⟩)
    · exact Or.inr (Or.inr ⟨reachable_trans hxy hyb, hza⟩)
  · rcases hyz with hyz | ⟨hya, hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inr (Or.inl ⟨hxa, reachable_trans (reachable_symm hE hyz) hyb⟩)
    · exact Or.inr (Or.inl ⟨hxa, hzb⟩)
    · exact Or.inl (reachable_trans hxa (reachable_symm hE hza))
  · rcases hyz with hyz | ⟨hya, hzb⟩ | ⟨hyb, hza⟩
    · exact Or.inr (Or.inr ⟨hxb, reachable_trans (reachable_symm hE hyz) hya⟩)
    · exact Or.inl (reachable_trans hxb (reachable_symm hE hzb))
    · exact Or.inr (Or.inr ⟨hxb, hza⟩)

private theorem mergedReach_symm {n : Nat} (E : Vertex n → Vertex n → Prop)
    (hE : ∀ x y, E x y → E y x) {a b x y : Vertex n}
    (hxy : mergedReach E a b x y) : mergedReach E a b y x := by
  rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · exact Or.inl (reachable_symm hE hxy)
  · exact Or.inr (Or.inr ⟨hyb, hxa⟩)
  · exact Or.inr (Or.inl ⟨hya, hxb⟩)

private theorem reach_addPair_to_merged {n : Nat} {E : Vertex n → Vertex n → Prop}
    (a b : Vertex n) {x y : Vertex n}
    (hxy : addPair E a b x y) : mergedReach E a b x y := by
  rcases hxy with h | h | h
  · exact Or.inl (Reachable.step (Reachable.refl x) h)
  · rcases h with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨Reachable.refl _, Reachable.refl _⟩)
  · rcases h with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr ⟨Reachable.refl _, Reachable.refl _⟩)

private theorem reach_old_to_addPair {n : Nat} {E : Vertex n → Vertex n → Prop}
    (a b : Vertex n) {x y : Vertex n} (hxy : Reachable n E x y) :
    Reachable n (addPair E a b) x y := by
  induction hxy with
  | refl => exact Reachable.refl _
  | step hpath hedge ih => exact Reachable.step ih (Or.inl hedge)

/-- Reachability after adding an undirected edge is exactly old reachability
with the two endpoint components merged. -/
theorem addPair_reachable_iff {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hE : ∀ x y, E x y → E y x) (a b x y : Vertex n) :
    Reachable n (addPair E a b) x y ↔ mergedReach E a b x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Reachable.refl _)
    | step huv hedge ih =>
      exact mergedReach_trans E hE ih (reach_addPair_to_merged a b hedge)
  · intro h
    rcases h with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact reach_old_to_addPair a b h
    · have hxab : Reachable n (addPair E a b) a b :=
        Reachable.step (Reachable.refl a) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact reachable_trans (reach_old_to_addPair a b hxa)
        (reachable_trans hxab (reach_old_to_addPair a b (reachable_symm hE hyb)))
    · have hba : Reachable n (addPair E a b) b a :=
        Reachable.step (Reachable.refl b) (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact reachable_trans (reach_old_to_addPair a b hxb)
        (reachable_trans hba (reach_old_to_addPair a b (reachable_symm hE hya)))

/-- The exact `MergeEquiv` premise for the finite component-count merge lemma. -/
theorem addPair_merge_equiv {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hE : ∀ x y, E x y → E y x) (a b : Vertex n) :
    MergeEquiv (R := Reachable n E) (S := Reachable n (addPair E a b))
      (a := a) (b := b) := by
  intro x y
  exact addPair_reachable_iff hE a b x y

end Arena.P002Foundations
end Flattened_Arena_ComponentMerge

-- Source: Arena.ComponentCount
section Flattened_Arena_ComponentCount
                           

/-!
# Finite component-count changes under one edge insertion

Combines the merge characterization of reachability with finite quotient
codes. Adding an undirected edge leaves the number of connected components
unchanged when its endpoints were already connected, and otherwise decreases
that number by exactly one.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- Two finite exact quotient codes of equal equivalence relations have equal
codomain sizes. -/
theorem finiteCode_card_eq {α : Type} {R S : α → α → Prop} {m n : Nat}
    (c : FiniteCode R m) (d : FiniteCode S n)
    (heq : ∀ x y, R x y ↔ S x y) : m = n := by
  let f : Fin m → Fin n := fun i =>
    d.code (Classical.choose (c.onto i))
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have hS := (d.exact _ _).mp hij
    have hR := (heq _ _).mpr hS
    have hcode := (c.exact _ _).2 hR
    rw [Classical.choose_spec (c.onto i), Classical.choose_spec (c.onto j)] at hcode
    exact hcode
  let g : Fin n → Fin m := fun i =>
    c.code (Classical.choose (d.onto i))
  have hg : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    have hR := (c.exact _ _).mp hij
    have hS := (heq _ _).mp hR
    have hcode := (d.exact _ _).2 hS
    rw [Classical.choose_spec (d.onto i), Classical.choose_spec (d.onto j)] at hcode
    exact hcode
  exact Nat.le_antisymm (fin_injective_le f hf) (fin_injective_le g hg)

private theorem reachable_equivalence {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hE : ∀ x y, E x y → E y x) : Equivalence (Reachable n E) := by
  refine ⟨fun x => Reachable.refl x, ?_, ?_⟩
  · intro x y h
    exact reachable_symm hE h
  · intro x y z hxy hyz
    exact reachable_trans hxy hyz

/-- Reachability classes for an edge-augmented symmetric relation are finite,
with the exact expected count transition. -/
theorem addPair_component_count_change {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hE : ∀ x y, E x y → E y x) (a b : Vertex n) :
    ∃ m k, Nonempty (FiniteCode (Reachable n E) m) ∧
      Nonempty (FiniteCode (Reachable n (addPair E a b)) k) ∧
      (Reachable n E a b → m = k) ∧
      (¬ Reachable n E a b → k + 1 = m) := by
  classical
  let R := Reachable n E
  let S := Reachable n (addPair E a b)
  have hR : Equivalence R := reachable_equivalence hE
  have hE' : ∀ x y, addPair E a b x y → addPair E a b y x :=
    addPair_symm hE a b
  have hS : Equivalence S := reachable_equivalence hE'
  let verts : Listing (Vertex n) := Listing.fin n
  obtain ⟨m, ⟨c⟩⟩ := finiteCode_exists verts hR
  obtain ⟨k, ⟨d⟩⟩ := finiteCode_exists verts hS
  refine ⟨m, k, ⟨c⟩, ⟨d⟩, ?_, ?_⟩
  · intro hab
    have heq : ∀ x y, R x y ↔ S x y := by
      intro x y
      constructor
      · intro h
        exact (addPair_reachable_iff hE a b x y).2 (Or.inl h)
      · intro h
        rcases (addPair_reachable_iff hE a b x y).1 h with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact h
        · exact reachable_trans hxa (reachable_trans hab (reachable_symm hE hyb))
        · exact reachable_trans hxb (reachable_trans (reachable_symm hE hab) (reachable_symm hE hya))
    exact finiteCode_card_eq c d heq
  · intro hab
    exact finite_class_count_merge hR
      (addPair_merge_equiv hE a b) hab c d

end Arena.P002Foundations
end Flattened_Arena_ComponentCount

-- Source: Arena.LocalLists
section Flattened_Arena_LocalLists
                                

/-! Counting external label choices and gluing a labeling across a deletion. -/

namespace Arena.P002Foundations

open Arena.Spec

theorem farTwo_iff_l21Far (a b : Fin 10) : FarTwo a b ↔ L21Far a b := by
  simp only [FarTwo, L21Far, Int.ofNat_eq_natCast]
  omega

theorem farTwo_symm {a b : Fin 10} (h : FarTwo a b) : FarTwo b a :=
  h.elim Or.inr Or.inl

/-- Glue a labeling of the deleted set to one of its complement. If each deleted
vertex has at most one outside neighbor, no new two-edge constraint can have
both endpoints outside. -/
theorem extend_from_external_lists {n : Nat} {A : Vertex n → Vertex n → Prop}
    {S : Vertex n → Prop} (hA : Adj n A) (old inside : Vertex n → Fin 10)
    (hout : L21Outside A S old)
    (hone : ∀ s u v, S s → ¬ S u → ¬ S v → A s u → A s v → u = v)
    (hExt : ∀ s, S s → ExternalOK A S old s (inside s))
    (hEdges : ∀ u v, S u → S v → A u v → FarTwo (inside u) (inside v))
    (hPaths : ∀ u w v, S u → S v → A u w → A w v → u ≠ v → inside u ≠ inside v) :
    L21Labeling n A := by
  classical
  let label : Vertex n → Fin 10 := fun u => if S u then inside u else old u
  refine ⟨label, ?_, ?_⟩
  · intro u v huv
    change L21Far (label u) (label v)
    apply (farTwo_iff_l21Far _ _).mp
    by_cases hu : S u <;> by_cases hv : S v
    · simpa [label, hu, hv] using hEdges u v hu hv huv
    · simpa [label, hu, hv] using (hExt u hu).1 v hv huv
    · simpa [label, hu, hv] using farTwo_symm ((hExt v hv).1 u hu (hA.1 u v huv))
    · simpa [label, hu, hv] using hout.1 u v hu hv huv
  · intro u w v huw hwv huv
    by_cases hu : S u <;> by_cases hv : S v
    · simpa [label, hu, hv] using hPaths u w v hu hv huw hwv huv
    · simpa [label, hu, hv] using (hExt u hu).2 w v hv huw hwv huv
    · simpa [label, hu, hv] using
        Ne.symm ((hExt v hv).2 w u hu (hA.1 w v hwv) (hA.1 u w huw) huv.symm)
    · by_cases hw : S w
      · exact False.elim (huv (hone w u v hw hu hv (hA.1 u w huw) hwv))
      · simpa [label, hu, hv] using hout.2 u w v hu hw hv huw hwv huv

/-- A band of width at most three, padded by repeated elements at the ends. -/
private def nearBand (a : Fin 10) : List (Fin 10) :=
  [⟨a.val - 1, by have := a.isLt; omega⟩, a,
    ⟨min (a.val + 1) 9, by omega⟩]

private theorem mem_nearBand_of_not_far {a c : Fin 10} (h : ¬ FarTwo c a) :
    c ∈ nearBand a := by
  unfold FarTwo at h
  simp only [nearBand, List.mem_cons, List.not_mem_nil, or_false]
  have hc := c.isLt
  by_cases hlt : c.val < a.val
  · exact Or.inl (Fin.ext (by dsimp; omega))
  · by_cases hgt : a.val < c.val
    · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
    · exact Or.inr (Or.inl (Fin.ext (by omega)))

private theorem length_flatMap_nearBand (near : List (Fin 10)) :
    (near.flatMap nearBand).length = 3 * near.length := by
  induction near with
  | nil => simp
  | cons a near ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 3 + 3 * near.length = 3 * (near.length + 1)
    omega

/-- Every forbidden-list entry can rule out at most one distinct palette value. -/
theorem palette_choices_of_avoid {k : Nat} {P : Fin 10 → Prop}
    (bad : List (Fin 10)) (hbudget : k + bad.length ≤ 10)
    (hgood : ∀ c, c ∉ bad → P c) : PaletteChoices k P := by
  classical
  let good := (List.finRange 10).filter (fun c => decide (c ∉ bad))
  have hnd : good.Nodup := List.filter_sublist.nodup (List.nodup_finRange 10)
  have hsub : List.finRange 10 ⊆ good ++ bad := by
    intro c hc
    apply List.mem_append.mpr
    by_cases hm : c ∈ bad
    · exact Or.inr hm
    · exact Or.inl (List.mem_filter.mpr ⟨hc, decide_eq_true hm⟩)
  have hlen := (List.nodup_finRange 10).length_le_of_subset hsub
  rw [List.length_finRange, List.length_append] at hlen
  have hk : k ≤ good.length := by omega
  let labels : Fin k → Fin 10 := fun i => good[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)
  refine ⟨labels, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj hnd).mp hij)
  · intro i
    apply hgood
    have hm : labels i ∈ good := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- Covering the labels on external edges and two-edge walks yields the stated
number of external choices: an edge label costs at most three palette values
and a two-edge label costs at most one. -/
theorem external_choices_of_cover {n : Nat} {A : Vertex n → Vertex n → Prop}
    {S : Vertex n → Prop} {old : Vertex n → Fin 10} {u : Vertex n} {k : Nat}
    (near two : List (Fin 10))
    (hnear : ∀ v, ¬ S v → A u v → old v ∈ near)
    (htwo : ∀ w v, ¬ S v → A u w → A w v → u ≠ v → old v ∈ two)
    (hbudget : k + 3 * near.length + two.length ≤ 10) :
    PaletteChoices k (ExternalOK A S old u) := by
  apply palette_choices_of_avoid (near.flatMap nearBand ++ two)
  · simpa only [List.length_append, length_flatMap_nearBand, Nat.add_assoc] using hbudget
  · intro c hc
    constructor
    · intro v hv huv
      apply Classical.byContradiction
      intro hfar
      exact hc (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨old v, hnear v hv huv, mem_nearBand_of_not_far hfar⟩)))
    · intro w v hv huw hwv huv heq
      exact hc (List.mem_append.mpr (Or.inr (heq.symm ▸ htwo w v hv huw hwv huv)))

/-- Among four distinct choices, at least one is far from a fixed neighbor. -/
theorem palette_four_far {P : Fin 10 → Prop} (h : PaletteChoices 4 P) (a : Fin 10) :
    ∃ c, P c ∧ FarTwo c a := by
  classical
  obtain ⟨labels, hinj, hP⟩ := h
  apply Classical.byContradiction
  intro hnone
  have hband : ∀ i, labels i ∈ nearBand a := fun i =>
    mem_nearBand_of_not_far (fun hfar => hnone ⟨labels i, hP i, hfar⟩)
  have hnd : ((List.finRange 4).map labels).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange 4).imp (fun hne heq => hne (hinj heq))
  have hsub : (List.finRange 4).map labels ⊆ nearBand a := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hband i
  have hlen := hnd.length_le_of_subset hsub
  simp [nearBand] at hlen

end Arena.P002Foundations
end Flattened_Arena_LocalLists

-- Source: Arena.ComponentLabeling
section Flattened_Arena_ComponentLabeling
                                
                           
                       

/-! Componentwise L(2,1)-labelings glue along the reachability quotient.
Isolated vertices do not require any labeling data from the caller. -/

namespace Arena.P002Foundations

open Arena.Spec

private theorem reachable_eq_from_isolated {n : Nat} {A : Vertex n → Vertex n → Prop}
    {r u : Vertex n} (hi : ¬ ∃ v, A r v) (h : Reachable n A r u) : r = u := by
  induction h with
  | refl => rfl
  | step _ h ih => exact (hi ⟨_, ih.symm ▸ h⟩).elim

/-- An isolated component has no edge or two-edge constraint, so it can be
labeled zero without inspecting any other component. -/
theorem isolated_component_labeling {n : Nat} {A : Vertex n → Vertex n → Prop}
    (r : Vertex n) (hi : ¬ ∃ v, A r v) :
    L21Outside A (fun u => ¬ Reachable n A r u) (fun _ => 0) := by
  classical
  constructor
  · intro u v hu _ huv
    have he := reachable_eq_from_isolated hi (Classical.byContradiction hu)
    exact (hi ⟨v, he.symm ▸ huv⟩).elim
  · intro u w _ hu _ _ huw _ _
    have he := reachable_eq_from_isolated hi (Classical.byContradiction hu)
    exact (hi ⟨w, he.symm ▸ huw⟩).elim

/-- Choose one labeling per reachability class. Every tested edge and every
tested two-edge path is contained in the class of its first vertex. -/
theorem l21_glue_components {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hs : ∀ u v, A u v → A v u)
    (hlocal : ∀ r, (∃ v, A r v) → ∃ label,
      L21Outside A (fun u => ¬ Reachable n A r u) label) : L21Labeling n A := by
  classical
  obtain ⟨_, ⟨classes⟩⟩ := finiteCode_exists (Listing.fin n)
    (R := Reachable n A) ⟨Reachable.refl, reachable_symm hs, reachable_trans⟩
  let rep i := Classical.choose (classes.onto i)
  have rep_code i : classes.code (rep i) = i := Classical.choose_spec (classes.onto i)
  have hfull r : ∃ label, L21Outside A (fun u => ¬ Reachable n A r u) label := by
    by_cases hr : ∃ v, A r v
    · exact hlocal r hr
    · exact ⟨_, isolated_component_labeling r hr⟩
  let compLab i := Classical.choose (hfull (rep i))
  have hcompLab i : L21Outside A (fun u => ¬ Reachable n A (rep i) u) (compLab i) :=
    Classical.choose_spec (hfull (rep i))
  have hrep u : Reachable n A (rep (classes.code u)) u :=
    (classes.exact _ _).mp (rep_code (classes.code u))
  let label u := compLab (classes.code u) u
  refine ⟨label, ?_, ?_⟩
  · intro u v huv
    have he : Reachable n A u v := Reachable.step (Reachable.refl _) huv
    have hcode := (classes.exact _ _).mpr he
    change L21Far (compLab (classes.code u) u) (compLab (classes.code v) v)
    rw [← hcode]
    exact (farTwo_iff_l21Far _ _).mp ((hcompLab (classes.code u)).1 u v
      (fun h => h (hrep u)) (fun h => h (reachable_trans (hrep u) he)) huv)
  · intro u w v huw hwv huv
    have h₁ : Reachable n A (rep (classes.code u)) w := Reachable.step (hrep u) huw
    have h₂ : Reachable n A (rep (classes.code u)) v := Reachable.step h₁ hwv
    have hcode := (classes.exact _ _).mpr (Reachable.step (Reachable.step (Reachable.refl u) huw) hwv)
    change compLab (classes.code u) u ≠ compLab (classes.code v) v
    rw [← hcode]
    exact (hcompLab (classes.code u)).2 u w v
      (fun h => h (hrep u)) (fun h => h h₁) (fun h => h h₂) huw hwv huv

/-- If a graph is disconnected, each component is a proper induced
subgraph. In the induction step its labelings therefore glue. -/
theorem l21_of_disconnected_proper_deletions {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hs : ∀ u v, A u v → A v u) (hdel : AllProperDeletionsLabelable A)
    (hdisc : ∃ u v, ¬ Reachable n A u v) : L21Labeling n A := by
  obtain ⟨u, v, hdis⟩ := hdisc
  apply l21_glue_components hs
  intro r _
  apply hdel
  by_cases hru : Reachable n A r u
  · exact ⟨v, fun hrv => hdis (reachable_trans (reachable_symm hs hru) hrv)⟩
  · exact ⟨u, hru⟩

theorem connected_of_unlabelable_proper_deletions {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hs : ∀ u v, A u v → A v u) (hdel : AllProperDeletionsLabelable A)
    (hnot : ¬ L21Labeling n A) (u v : Vertex n) : Reachable n A u v :=
  Classical.byContradiction (fun huv => hnot (l21_of_disconnected_proper_deletions hs hdel ⟨u, v, huv⟩))

end Arena.P002Foundations
end Flattened_Arena_ComponentLabeling

-- Source: Arena.ShortCycleConsequences
section Flattened_Arena_ShortCycleConsequences
                        

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

theorem twoPath_interior_distinct_left
    (hadj : Adj n A) {u w : Vertex n} (huw : A u w) : u ≠ w := by
  intro heq
  subst w
  exact hadj.2 u huw

theorem twoPath_interior_distinct_right
    (hadj : Adj n A) {w v : Vertex n} (hwv : A w v) : w ≠ v := by
  intro heq
  subst v
  exact hadj.2 w hwv

theorem no_triangle_shortcut_of_noShortCycles
    (hadj : Adj n A) (hshort : NoShortCycles n A)
    {u w v : Vertex n}
    (huw : A u w) (hwv : A w v) (huv : A u v)
    (huvNe : u ≠ v) : False := by
  have huwNe : u ≠ w := twoPath_interior_distinct_left hadj huw
  have hwvNe : w ≠ v := twoPath_interior_distinct_right hadj hwv
  have hvu : A v u := hadj.1 u v huv
  exact hshort.1 u w v huwNe hwvNe (Ne.symm huvNe) ⟨huw, hwv, hvu⟩

theorem distinct_twoPath_has_no_edge_shortcut
    (hadj : Adj n A) (hshort : NoShortCycles n A)
    {u w v : Vertex n}
    (huw : A u w) (hwv : A w v) (huvNe : u ≠ v) : ¬ A u v := by
  intro huv
  exact no_triangle_shortcut_of_noShortCycles hadj hshort huw hwv huv huvNe

theorem subcubic_eliminates_four_distinct_neighbors
    (hsub : Subcubic n A) (v a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hva : A v a) (hvb : A v b) (hvc : A v c) (hvd : A v d) : False := by
  exact hsub v ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hva, hvb, hvc, hvd⟩

end Arena.P002Foundations
end Flattened_Arena_ShortCycleConsequences

-- Source: Arena.GraphDegree
section Flattened_Arena_GraphDegree
                                  
                            
                                   

/-! Finite neighbor-cardinality facts for subcubic graphs. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- Duplicate-free listing positions produce distinct neighbors. -/
private theorem listing_get_injective {α : Type} (s : Listing α) :
    Function.Injective (fun i : Fin s.card => s.xs.get i) := by
  intro i j hij
  apply Fin.ext
  change s.xs[i.val]'(by simpa [Listing.card] using i.isLt) =
      s.xs[j.val]'(by simpa [Listing.card] using j.isLt) at hij
  exact ((List.Nodup.getElem_inj s.nd).mp hij)

/-- Four distinct entries in a finite neighbor listing contradict subcubicity. -/
theorem subcubic_four_neighbor_exclusion {n : Nat}
    (A : Vertex n → Vertex n → Prop) (hsub : Subcubic n A) (v : Vertex n)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hva : A v a) (hvb : A v b) (hvc : A v c) (hvd : A v d) : False := by
  exact hsub v ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hva, hvb, hvc, hvd⟩

/-- Subcubicity bounds the finite ambient neighbor listing by three. -/
theorem subcubic_neighbor_card_le_three {n : Nat}
    (A : Vertex n → Vertex n → Prop) (hsub : Subcubic n A) (v : Vertex n) :
    (ambientNeighborListing A v).card ≤ 3 := by
  classical
  let s := ambientNeighborListing A v
  apply Classical.byContradiction
  intro hnot
  have hnot' : ¬ s.card ≤ 3 := by simpa [s] using hnot
  have hfour : 4 ≤ s.card := by omega
  let i0 : Fin s.card := ⟨0, by omega⟩
  let i1 : Fin s.card := ⟨1, by omega⟩
  let i2 : Fin s.card := ⟨2, by omega⟩
  let i3 : Fin s.card := ⟨3, by omega⟩
  let a := (s.xs.get i0).val
  let b := (s.xs.get i1).val
  let c := (s.xs.get i2).val
  let d := (s.xs.get i3).val
  have hidx : ∀ i j : Fin s.card, s.xs.get i = s.xs.get j → i = j :=
    listing_get_injective s
  have hab : a ≠ b := by
    intro h
    have heq : s.xs.get i0 = s.xs.get i1 := Subtype.ext h
    have hi := hidx i0 i1 heq
    have hv := congrArg Fin.val hi
    dsimp [i0, i1] at hv
    omega
  have hac : a ≠ c := by
    intro h
    have heq : s.xs.get i0 = s.xs.get i2 := Subtype.ext h
    have hi := hidx i0 i2 heq
    have hv := congrArg Fin.val hi
    dsimp [i0, i2] at hv
    omega
  have had : a ≠ d := by
    intro h
    have heq : s.xs.get i0 = s.xs.get i3 := Subtype.ext h
    have hi := hidx i0 i3 heq
    have hv := congrArg Fin.val hi
    dsimp [i0, i3] at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have heq : s.xs.get i1 = s.xs.get i2 := Subtype.ext h
    have hi := hidx i1 i2 heq
    have hv := congrArg Fin.val hi
    dsimp [i1, i2] at hv
    omega
  have hbd : b ≠ d := by
    intro h
    have heq : s.xs.get i1 = s.xs.get i3 := Subtype.ext h
    have hi := hidx i1 i3 heq
    have hv := congrArg Fin.val hi
    dsimp [i1, i3] at hv
    omega
  have hcd : c ≠ d := by
    intro h
    have heq : s.xs.get i2 = s.xs.get i3 := Subtype.ext h
    have hi := hidx i2 i3 heq
    have hv := congrArg Fin.val hi
    dsimp [i2, i3] at hv
    omega
  have hva : A v a := (s.xs.get i0).property
  have hvb : A v b := (s.xs.get i1).property
  have hvc : A v c := (s.xs.get i2).property
  have hvd : A v d := (s.xs.get i3).property
  exact hsub v ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hva, hvb, hvc, hvd⟩

/-- The component degree from Block 1 is bounded by three under Subcubic. -/
theorem component_degree_le_three {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (hsub : Subcubic n A) (v : ComponentVertices n A root) :
    componentDegree v ≤ 3 := by
  simpa [componentDegree, componentNeighborListing, ambientNeighborListing] using
    subcubic_neighbor_card_le_three A hsub v.val

/-- The named milestone propositions from `GraphDegreeMilestones.lean` now hold. -/
theorem subcubic_graph_degree_milestones {n : Nat}
    (A : Vertex n → Vertex n → Prop) :
    subcubicNeighborCardBoundStatement A ∧ subcubicFourNeighborExclusionStatement A := by
  constructor
  · intro hsub v
    exact subcubic_neighbor_card_le_three A hsub v
  · intro hsub v a b c d hab hac had hbc hbd hcd hva hvb hvc hvd
    exact subcubic_four_neighbor_exclusion A hsub v a b c d
      hab hac had hbc hbd hcd hva hvb hvc hvd

end Arena.P002Foundations
end Flattened_Arena_GraphDegree

-- Source: Arena.ShortWalkMilestones
section Flattened_Arena_ShortWalkMilestones
                                   

/-!
# Block 3: short non-backtracking closed walks

For lengths 3 through 6, a cyclic walk records one edge at every step and
forbids immediate reversal at every cyclic position. The length-six predicate
also records the only remaining possible nonlocal repetitions (opposite
vertices) separately in the theorem proof.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- A cyclic closed non-backtracking walk of length three. -/
def ClosedNBWalk3 {n : Nat} (A : Vertex n → Vertex n → Prop)
    (a b c : Vertex n) : Prop :=
  A a b ∧ A b c ∧ A c a ∧ c ≠ b ∧ a ≠ c ∧ b ≠ a

/-- A cyclic closed non-backtracking walk of length four. -/
def ClosedNBWalk4 {n : Nat} (A : Vertex n → Vertex n → Prop)
    (a b c d : Vertex n) : Prop :=
  A a b ∧ A b c ∧ A c d ∧ A d a ∧
    a ≠ c ∧ b ≠ d ∧ c ≠ a ∧ d ≠ b

/-- A cyclic closed non-backtracking walk of length five. -/
def ClosedNBWalk5 {n : Nat} (A : Vertex n → Vertex n → Prop)
    (a b c d e : Vertex n) : Prop :=
  A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e a ∧
    a ≠ c ∧ b ≠ d ∧ c ≠ e ∧ d ≠ a ∧ e ≠ b

/-- A cyclic closed non-backtracking walk of length six. -/
def ClosedNBWalk6 {n : Nat} (A : Vertex n → Vertex n → Prop)
    (a b c d e f : Vertex n) : Prop :=
  A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e f ∧ A f a ∧
    a ≠ c ∧ b ≠ d ∧ c ≠ e ∧ d ≠ f ∧ e ≠ a ∧ f ≠ b

/-- Atomic Block 3 milestone: no cyclic non-backtracking closed walk of any
length 3, 4, 5, or 6 exists in a loopless graph satisfying `NoShortCycles`. -/
def no_short_closed_walks_statement {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ _hadj : Adj n A, ∀ _hshort : NoShortCycles n A,
    (∀ a b c, ¬ ClosedNBWalk3 A a b c) ∧
    (∀ a b c d, ¬ ClosedNBWalk4 A a b c d) ∧
    (∀ a b c d e, ¬ ClosedNBWalk5 A a b c d e) ∧
    (∀ a b c d e f, ¬ ClosedNBWalk6 A a b c d e f)

end Arena.P002Foundations
end Flattened_Arena_ShortWalkMilestones

-- Source: Arena.ShortWalk
section Flattened_Arena_ShortWalk
                                

/-! Short cyclic non-backtracking walks force forbidden short cycles. -/

namespace Arena.P002Foundations

open Arena.Spec

private theorem arenaFlat_ShortWalk_edge_ne {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hadj : Adj n A) {u v : Vertex n} (huv : A u v) : u ≠ v := by
  intro h
  subst v
  exact hadj.2 u huv

private theorem triangle_forbidden {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hshort : NoShortCycles n A)
    {a b c : Vertex n} (hab : A a b) (hbc : A b c) (hca : A c a)
    (habNe : a ≠ b) (hbcNe : b ≠ c) (hcaNe : c ≠ a) : False := by
  exact hshort.1 a b c habNe hbcNe hcaNe ⟨hab, hbc, hca⟩

private theorem walk5_opposite_ne {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hadj : Adj n A) (hshort : NoShortCycles n A)
    {b c d e : Vertex n}
    (hbc : A b c) (hcd : A c d) (hde : A d e)
    (hbd : b ≠ d) : b ≠ e := by
  intro hbe
  subst e
  exact triangle_forbidden hshort hbc hcd hde
    (arenaFlat_ShortWalk_edge_ne hadj hbc) (arenaFlat_ShortWalk_edge_ne hadj hcd) hbd.symm

private theorem walk6_opposite_ne {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hadj : Adj n A) (hshort : NoShortCycles n A)
    {a b c d e f : Vertex n}
    (hab : A a b) (hbc : A b c) (hcd : A c d)
    (hde : A d e) (hef : A e f) (hfa : A f a)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) :
    a ≠ d ∧ b ≠ e ∧ c ≠ f := by
  have had : a ≠ d := by
    intro h
    subst d
    exact triangle_forbidden hshort hab hbc hcd
      (arenaFlat_ShortWalk_edge_ne hadj hab) (arenaFlat_ShortWalk_edge_ne hadj hbc) hac.symm
  have hbe : b ≠ e := by
    intro h
    subst e
    exact triangle_forbidden hshort hbc hcd hde
      (arenaFlat_ShortWalk_edge_ne hadj hbc) (arenaFlat_ShortWalk_edge_ne hadj hcd) hbd.symm
  have hcf : c ≠ f := by
    intro h
    subst f
    exact triangle_forbidden hshort hcd hde hef
      (arenaFlat_ShortWalk_edge_ne hadj hcd) (arenaFlat_ShortWalk_edge_ne hadj hde) hce.symm
  exact ⟨had, hbe, hcf⟩

/-- No cyclic non-backtracking closed walk of length 3, 4, 5, or 6 exists in a
loopless graph satisfying the four frozen `NoShortCycles` exclusions. -/
theorem no_short_closed_walks {n : Nat} (A : Vertex n → Vertex n → Prop) :
    no_short_closed_walks_statement A := by
  intro hadj hshort
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c hwalk
    rcases hwalk with ⟨hab, hbc, hca, hcb, hac, hba⟩
    exact triangle_forbidden hshort hab hbc hca
      (arenaFlat_ShortWalk_edge_ne hadj hab) (arenaFlat_ShortWalk_edge_ne hadj hbc) (arenaFlat_ShortWalk_edge_ne hadj hca)
  · intro a b c d hwalk
    rcases hwalk with ⟨hab, hbc, hcd, hda, hac, hbd, hca, hdb⟩
    exact hshort.2.1 a b c d
      (arenaFlat_ShortWalk_edge_ne hadj hab) hac (arenaFlat_ShortWalk_edge_ne hadj hda).symm
      (arenaFlat_ShortWalk_edge_ne hadj hbc) hbd (arenaFlat_ShortWalk_edge_ne hadj hcd) ⟨hab, hbc, hcd, hda⟩
  · intro a b c d e hwalk
    rcases hwalk with ⟨hab, hbc, hcd, hde, hea, hac, hbd, hce, hda, heb⟩
    have hbe : b ≠ e := walk5_opposite_ne hadj hshort hbc hcd hde hbd
    exact hshort.2.2.1 a b c d e
      (arenaFlat_ShortWalk_edge_ne hadj hab) hac hda.symm (arenaFlat_ShortWalk_edge_ne hadj hea).symm
      (arenaFlat_ShortWalk_edge_ne hadj hbc) hbd hbe (arenaFlat_ShortWalk_edge_ne hadj hcd) hce (arenaFlat_ShortWalk_edge_ne hadj hde)
      ⟨hab, hbc, hcd, hde, hea⟩
  · intro a b c d e f hwalk
    rcases hwalk with ⟨hab, hbc, hcd, hde, hef, hfa,
      hac, hbd, hce, hdf, hea, hfb⟩
    obtain ⟨had, hbe, hcf⟩ :=
      walk6_opposite_ne hadj hshort hab hbc hcd hde hef hfa hac hbd hce
    exact hshort.2.2.2 a b c d e f
      (arenaFlat_ShortWalk_edge_ne hadj hab) hac had hea.symm (arenaFlat_ShortWalk_edge_ne hadj hfa).symm
      (arenaFlat_ShortWalk_edge_ne hadj hbc) hbd hbe hfb.symm
      (arenaFlat_ShortWalk_edge_ne hadj hcd) hce hcf (arenaFlat_ShortWalk_edge_ne hadj hde) hdf (arenaFlat_ShortWalk_edge_ne hadj hef)
      ⟨hab, hbc, hcd, hde, hef, hfa⟩

/-- The named Block 3 short-walk milestone holds. -/
theorem block3_short_walk_milestone {n : Nat}
    (A : Vertex n → Vertex n → Prop) : no_short_closed_walks_statement A :=
  no_short_closed_walks A

end Arena.P002Foundations
end Flattened_Arena_ShortWalk

-- Source: Arena.FaceWalkBridgeMilestones
section Flattened_Arena_FaceWalkBridgeMilestones
                            
                             
                        
                      

/-!
# Block 4: face-orbit to cyclic-walk bridge

Under minimum component degree at least two, every face-step transition avoids
immediate reversal. Consequently a face orbit of period 3 through 6 would be a
forbidden cyclic walk from Block 3. The resulting milestone is the lower bound
seven on every face-boundary length in such a component.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- A component has minimum degree at least two. -/
def component_min_degree_two {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} : Prop :=
  ∀ v : ComponentVertices n A root, 2 ≤ componentDegree v

/-- Face-boundary lower-bound milestone under the explicit minimum-degree
hypothesis. A representative dart is included to identify the face fiber. -/
def face_boundary_ge_seven_statement {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (_hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (_hshort : NoShortCycles n A)
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (_hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hadj.1 rot) k d.1 = e.1) : Prop :=
  component_min_degree_two (A := A) (root := root) →
  (∀ d : ComponentDart n A root,
      7 ≤ componentFacePeriod hadj.1 rot root hrotTail hrotInj d) ∧
    (∀ i : Fin faceCount, ∀ d : ComponentDart n A root,
      faceCode d = i →
        7 ≤ componentFaceBoundaryLength faceCount faceCode i)

end Arena.P002Foundations
end Flattened_Arena_FaceWalkBridgeMilestones

-- Source: Arena.FaceWalkBridge
section Flattened_Arena_FaceWalkBridge
                                     
                        

/-! Face-step transitions and periodic facial walks. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- A degree-at-least-two vertex has a neighbor distinct from any specified
incident neighbor. -/
private theorem second_neighbor_of_degree_two {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (v : ComponentVertices n A root) (d : Dart n A)
    (_hdTail : tail d = v.val) (hdeg : 2 ≤ componentDegree v) :
    ∃ w : Vertex n, A v.val w ∧ w ≠ head d := by
  classical
  let s := componentNeighborListing v
  have hlen : 2 ≤ s.xs.length := by
    simpa [s, componentDegree, Listing.card] using hdeg
  have hlen' : 2 ≤ s.card := by simpa [Listing.card] using hlen
  let i0 : Fin s.card := ⟨0, by omega⟩
  let i1 : Fin s.card := ⟨1, by omega⟩
  let w0 := (s.xs.get i0).val
  let w1 := (s.xs.get i1).val
  have hne : w0 ≠ w1 := by
    intro heq
    have hget : s.xs.get i0 = s.xs.get i1 := Subtype.ext heq
    change s.xs[i0.val]'(by simpa [Listing.card] using i0.isLt) =
        s.xs[i1.val]'(by simpa [Listing.card] using i1.isLt) at hget
    have hi := (List.Nodup.getElem_inj s.nd).mp hget
    have : (i0.val : Nat) = i1.val := hi
    dsimp [i0, i1] at this
    omega
  have hw0 : A v.val w0 := (s.xs.get i0).property
  have hw1 : A v.val w1 := (s.xs.get i1).property
  by_cases h0 : w0 = head d
  · exact ⟨w1, hw1, fun h => hne (h0.trans h.symm)⟩
  · exact ⟨w0, hw0, h0⟩

/-- In a degree-at-least-two component, face-step does not reverse the dart
immediately before it. -/
private theorem component_faceStep_not_backtrack {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hadj : Adj n A)
    (rot : Dart n A → Dart n A)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root) :
    FaceStep hadj.1 rot d.val ≠ reverseDart hadj.1 d.val := by
  let v : ComponentVertices n A root :=
    ⟨head d.val, Reachable.step d.property d.val.2⟩
  let rev := reverseDart hadj.1 d.val
  have hvTail : tail rev = v.val := rfl
  have hdeg := hmin v
  obtain ⟨w, hw, hne⟩ := second_neighbor_of_degree_two v rev hvTail hdeg
  exact faceStep_not_backtrack_of_second_neighbor hadj.1 hadj.2 rot hrotCycle
    d.val w hw hne

/-- The face-step functional graph gives the next tail as the previous dart's
head, and a length-two return would force immediate reversal. -/
private theorem face_component_no_backtrack {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root) :
    tail d.val ≠ tail
      (componentFaceStep hadj.1 rot root hrotTail
        (componentFaceStep hadj.1 rot root hrotTail d)).val := by
  intro heq
  let d1 := componentFaceStep hadj.1 rot root hrotTail d
  have hnb := component_faceStep_not_backtrack hadj rot hrotCycle hmin d
  have htail1 := faceStep_tail hadj.1 rot hrotTail d.val
  have htail2 := faceStep_tail hadj.1 rot hrotTail d1.val
  have hhead : head d1.val = tail d.val := htail2.symm.trans heq.symm
  have hreverse : d1.val = reverseDart hadj.1 d.val := by
    apply Subtype.ext
    apply Prod.ext
    · exact htail1
    · exact hhead
  have hnb' : FaceStep hadj.1 rot d.val ≠ reverseDart hadj.1 d.val := by
    simpa [d1] using hnb
  exact hnb' hreverse

/-- Tail vertex at index `k` in the forward face-step orbit of `d`. -/
def faceOrbitTail {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (F : ComponentDart n A root → ComponentDart n A root)
    (d : ComponentDart n A root) (k : Nat) : Vertex n :=
  tail (iterateMap F k d).val

theorem iterateMap_succ_right {α : Type} (F : α → α) (k : Nat) (x : α) :
    iterateMap F (k + 1) x = F (iterateMap F k x) := by
  calc
    iterateMap F (k + 1) x = iterateMap F (1 + k) x := by rw [Nat.add_comm]
    _ = iterateMap F 1 (iterateMap F k x) := iterateMap_add F 1 k x
    _ = F (iterateMap F k x) := rfl

theorem iterateMap_two_succ_right {α : Type} (F : α → α) (k : Nat) (x : α) :
    iterateMap F (k + 2) x = F (F (iterateMap F k x)) := by
  calc
    iterateMap F (k + 2) x = iterateMap F ((k + 1) + 1) x := by congr 2 <;> omega
    _ = F (iterateMap F (k + 1) x) := iterateMap_succ_right F (k + 1) x
    _ = F (F (iterateMap F k x)) := congrArg F (iterateMap_succ_right F k x)

theorem iterateMap_periodic {α : Type} (F : α → α) (x : α) (p : Nat)
    (hp : iterateMap F p x = x) (k : Nat) :
    iterateMap F (k + p) x = iterateMap F k x := by
  rw [iterateMap_add, hp]

theorem faceOrbitTail_periodic {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (F : ComponentDart n A root → ComponentDart n A root)
    (d : ComponentDart n A root) (p : Nat)
    (hp : iterateMap F p d = d) (k : Nat) :
    faceOrbitTail F d (k + p) = faceOrbitTail F d k := by
  exact congrArg (fun z : ComponentDart n A root => tail z.val)
    (iterateMap_periodic F d p hp k)

theorem faceOrbit_edge {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (F : ComponentDart n A root → ComponentDart n A root)
    (hstep : ∀ d, A (tail d.val) (tail (F d).val))
    (d : ComponentDart n A root) (k : Nat) :
    A (faceOrbitTail F d k) (faceOrbitTail F d (k + 1)) := by
  change A (tail (iterateMap F k d).val) (tail (iterateMap F (k + 1) d).val)
  rw [iterateMap_succ_right]
  exact hstep (iterateMap F k d)

theorem faceOrbit_no_backtrack {n : Nat} {A : Vertex n → Vertex n → Prop}
    {root : Vertex n} (F : ComponentDart n A root → ComponentDart n A root)
    (hstepNoBack : ∀ d,
      tail d.val ≠ tail (F (F d)).val)
    (d : ComponentDart n A root) (k : Nat) :
    faceOrbitTail F d k ≠ faceOrbitTail F d (k + 2) := by
  change tail (iterateMap F k d).val ≠ tail (iterateMap F (k + 2) d).val
  rw [iterateMap_two_succ_right]
  exact hstepNoBack (iterateMap F k d)

private theorem closedNBWalk3_of_period {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (F : ComponentDart n A root → ComponentDart n A root)
    (hstep : ∀ d, A (tail d.val) (tail (F d).val))
    (hstepNoBack : ∀ d, tail d.val ≠ tail (F (F d)).val)
    (d : ComponentDart n A root) (hp : iterateMap F 3 d = d) :
    ClosedNBWalk3 A (faceOrbitTail F d 0) (faceOrbitTail F d 1)
      (faceOrbitTail F d 2) := by
  let v := faceOrbitTail F d
  have h30 : v 3 = v 0 := by
    simpa [v] using faceOrbitTail_periodic F d 3 hp 0
  have h41 : v 4 = v 1 := by
    simpa [v] using faceOrbitTail_periodic F d 3 hp 1
  have e0 : A (v 0) (v 1) := faceOrbit_edge F hstep d 0
  have e1 : A (v 1) (v 2) := faceOrbit_edge F hstep d 1
  have e2 : A (v 2) (v 3) := faceOrbit_edge F hstep d 2
  have n0 : v 0 ≠ v 2 := faceOrbit_no_backtrack F hstepNoBack d 0
  have n1 : v 1 ≠ v 3 := faceOrbit_no_backtrack F hstepNoBack d 1
  have n2 : v 2 ≠ v 4 := faceOrbit_no_backtrack F hstepNoBack d 2
  unfold ClosedNBWalk3
  refine ⟨e0, e1, ?_, ?_, n0, ?_⟩
  · simpa [h30] using e2
  · simpa [h41] using n2
  · simpa [h30] using n1

private theorem closedNBWalk4_of_period {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (F : ComponentDart n A root → ComponentDart n A root)
    (hstep : ∀ d, A (tail d.val) (tail (F d).val))
    (hstepNoBack : ∀ d, tail d.val ≠ tail (F (F d)).val)
    (d : ComponentDart n A root) (hp : iterateMap F 4 d = d) :
    ClosedNBWalk4 A (faceOrbitTail F d 0) (faceOrbitTail F d 1)
      (faceOrbitTail F d 2) (faceOrbitTail F d 3) := by
  let v := faceOrbitTail F d
  have h40 : v 4 = v 0 := by simpa [v] using faceOrbitTail_periodic F d 4 hp 0
  have h51 : v 5 = v 1 := by simpa [v] using faceOrbitTail_periodic F d 4 hp 1
  have e0 : A (v 0) (v 1) := faceOrbit_edge F hstep d 0
  have e1 : A (v 1) (v 2) := faceOrbit_edge F hstep d 1
  have e2 : A (v 2) (v 3) := faceOrbit_edge F hstep d 2
  have e3 : A (v 3) (v 4) := faceOrbit_edge F hstep d 3
  have n0 : v 0 ≠ v 2 := faceOrbit_no_backtrack F hstepNoBack d 0
  have n1 : v 1 ≠ v 3 := faceOrbit_no_backtrack F hstepNoBack d 1
  unfold ClosedNBWalk4
  refine ⟨e0, e1, e2, ?_, n0, n1, ?_, ?_⟩
  · simpa [h40] using e3
  · exact n0.symm
  · exact n1.symm

private theorem closedNBWalk5_of_period {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (F : ComponentDart n A root → ComponentDart n A root)
    (hstep : ∀ d, A (tail d.val) (tail (F d).val))
    (hstepNoBack : ∀ d, tail d.val ≠ tail (F (F d)).val)
    (d : ComponentDart n A root) (hp : iterateMap F 5 d = d) :
    ClosedNBWalk5 A (faceOrbitTail F d 0) (faceOrbitTail F d 1)
      (faceOrbitTail F d 2) (faceOrbitTail F d 3) (faceOrbitTail F d 4) := by
  let v := faceOrbitTail F d
  have h50 : v 5 = v 0 := by simpa [v] using faceOrbitTail_periodic F d 5 hp 0
  have h61 : v 6 = v 1 := by simpa [v] using faceOrbitTail_periodic F d 5 hp 1
  have e0 : A (v 0) (v 1) := faceOrbit_edge F hstep d 0
  have e1 : A (v 1) (v 2) := faceOrbit_edge F hstep d 1
  have e2 : A (v 2) (v 3) := faceOrbit_edge F hstep d 2
  have e3 : A (v 3) (v 4) := faceOrbit_edge F hstep d 3
  have e4 : A (v 4) (v 5) := faceOrbit_edge F hstep d 4
  have n0 : v 0 ≠ v 2 := faceOrbit_no_backtrack F hstepNoBack d 0
  have n1 : v 1 ≠ v 3 := faceOrbit_no_backtrack F hstepNoBack d 1
  have n2 : v 2 ≠ v 4 := faceOrbit_no_backtrack F hstepNoBack d 2
  have n3 : v 3 ≠ v 5 := faceOrbit_no_backtrack F hstepNoBack d 3
  have n4 : v 4 ≠ v 6 := faceOrbit_no_backtrack F hstepNoBack d 4
  unfold ClosedNBWalk5
  refine ⟨e0, e1, e2, e3, ?_, n0, n1, n2, ?_, ?_⟩
  · simpa [h50] using e4
  · simpa [h50] using n3
  · simpa [h61] using n4

private theorem closedNBWalk6_of_period {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (F : ComponentDart n A root → ComponentDart n A root)
    (hstep : ∀ d, A (tail d.val) (tail (F d).val))
    (hstepNoBack : ∀ d, tail d.val ≠ tail (F (F d)).val)
    (d : ComponentDart n A root) (hp : iterateMap F 6 d = d) :
    ClosedNBWalk6 A (faceOrbitTail F d 0) (faceOrbitTail F d 1)
      (faceOrbitTail F d 2) (faceOrbitTail F d 3) (faceOrbitTail F d 4)
      (faceOrbitTail F d 5) := by
  let v := faceOrbitTail F d
  have h60 : v 6 = v 0 := by simpa [v] using faceOrbitTail_periodic F d 6 hp 0
  have h71 : v 7 = v 1 := by simpa [v] using faceOrbitTail_periodic F d 6 hp 1
  have h82 : v 8 = v 2 := by simpa [v] using faceOrbitTail_periodic F d 6 hp 2
  have e0 : A (v 0) (v 1) := faceOrbit_edge F hstep d 0
  have e1 : A (v 1) (v 2) := faceOrbit_edge F hstep d 1
  have e2 : A (v 2) (v 3) := faceOrbit_edge F hstep d 2
  have e3 : A (v 3) (v 4) := faceOrbit_edge F hstep d 3
  have e4 : A (v 4) (v 5) := faceOrbit_edge F hstep d 4
  have e5 : A (v 5) (v 6) := faceOrbit_edge F hstep d 5
  have n0 : v 0 ≠ v 2 := faceOrbit_no_backtrack F hstepNoBack d 0
  have n1 : v 1 ≠ v 3 := faceOrbit_no_backtrack F hstepNoBack d 1
  have n2 : v 2 ≠ v 4 := faceOrbit_no_backtrack F hstepNoBack d 2
  have n3 : v 3 ≠ v 5 := faceOrbit_no_backtrack F hstepNoBack d 3
  have n4 : v 4 ≠ v 6 := faceOrbit_no_backtrack F hstepNoBack d 4
  have n5 : v 5 ≠ v 7 := faceOrbit_no_backtrack F hstepNoBack d 5
  unfold ClosedNBWalk6
  refine ⟨e0, e1, e2, e3, e4, ?_, n0, n1, n2, n3, ?_, ?_⟩
  · simpa [h60] using e5
  · simpa [h60] using n4
  · simpa [h71] using n5

/-- Under minimum component degree two, every face-step orbit has period at
least seven. Periods 1 and 2 contradict rotation/non-backtracking; periods 3
through 6 contradict Block 3. -/
theorem face_period_ge_seven {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hshort : NoShortCycles n A)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root) :
    7 ≤ componentFacePeriod hadj.1 rot root hrotTail hrotInj d := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  let p := componentFacePeriod hadj.1 rot root hrotTail hrotInj d
  have hp := (leastReturnPeriod_spec F
    (componentFaceReturns hadj.1 rot root hrotTail hrotInj) d).1
  have hret : iterateMap F p d = d := hp.2
  apply Classical.byContradiction
  intro hnot
  have hpCases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by
    have hpPositive : 0 < p := by
      change 0 < leastReturnPeriod F (componentFaceReturns hadj.1 rot root hrotTail hrotInj) d
      exact hp.1
    have hnot' : ¬ 7 ≤ p := by change ¬ 7 ≤ p at hnot; exact hnot
    omega
  have hstep : ∀ x : ComponentDart n A root,
      A (tail x.val) (tail (F x).val) := by
    intro x
    change A (tail x.val) (tail (FaceStep hadj.1 rot x.val))
    rw [faceStep_tail hadj.1 rot hrotTail]
    exact x.val.2
  have hno : ∀ x : ComponentDart n A root,
      tail x.val ≠ tail (F (F x)).val := by
    intro x
    exact face_component_no_backtrack hadj rot hrotTail hrotCycle hmin x
  have hshortWalk := no_short_closed_walks A hadj hshort
  rcases hpCases with hp1 | hpCases
  · have hfix : FaceStep hadj.1 rot d.val = d.val := by
      have hv := congrArg (fun z : ComponentDart n A root => z.val) hret
      simpa [p, F, hp1, componentFaceStep, iterateMap] using hv
    exact (faceStep_ne_self_of_irrefl hadj.1 hadj.2 rot hrotTail d.val) hfix
  rcases hpCases with hp2 | hpCases
  · have hperiodTail : tail d.val = tail (F (F d)).val := by
      have hv := congrArg (fun z : ComponentDart n A root => tail z.val) hret
      simpa [p, F, hp2, iterateMap] using hv.symm
    exact (hno d) hperiodTail
  rcases hpCases with hp3 | hpCases
  · have hwalk := closedNBWalk3_of_period F hstep hno d (by simpa [p, F, hp3] using hret)
    exact hshortWalk.1 _ _ _ hwalk
  rcases hpCases with hp4 | hpCases
  · have hwalk := closedNBWalk4_of_period F hstep hno d (by simpa [p, F, hp4] using hret)
    exact hshortWalk.2.1 _ _ _ _ hwalk
  rcases hpCases with hp5 | hp6
  · have hwalk := closedNBWalk5_of_period F hstep hno d (by simpa [p, F, hp5] using hret)
    exact hshortWalk.2.2.1 _ _ _ _ _ hwalk
  · have hwalk := closedNBWalk6_of_period F hstep hno d (by simpa [p, F, hp6] using hret)
    exact hshortWalk.2.2.2 _ _ _ _ _ _ hwalk

/-- Face-boundary length equals its orbit period, so all boundaries in a
minimum-degree-two component have length at least seven. -/
theorem face_boundary_ge_seven {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hshort : NoShortCycles n A)
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hadj.1 rot) k d.val = e.val) :
    face_boundary_ge_seven_statement hadj rot hrotTail hrotInj hrotCycle
      hshort faceCount faceCode hcode := by
  intro hmin'
  constructor
  · intro d
    exact face_period_ge_seven hadj rot hrotTail hrotInj hrotCycle hshort hmin' d
  · intro i d hdi
    rw [component_faceCode_boundary_length_eq_period hadj.1 rot root hrotTail hrotInj
      faceCount faceCode hcode i d hdi]
    exact face_period_ge_seven hadj rot hrotTail hrotInj hrotCycle hshort hmin' d

end Arena.P002Foundations
end Flattened_Arena_FaceWalkBridge

-- Source: Arena.FaceVertexIncidenceMilestones
section Flattened_Arena_FaceVertexIncidenceMilestones
                            
                        

/-!
# Block 2: face-boundary vertex-occurrence milestones

A vertex occurrence is represented by a component dart whose tail is that
vertex. The face-code fiber containing the dart is its face boundary. This
module states the per-vertex counting milestone, including its degree-two
corollary; it does not assert any face-length lower bound or discharging result.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- The component darts leaving a fixed vertex, in the inherited finite order. -/
noncomputable def vertexDartListing {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (v : ComponentVertices n A root) :
    Listing {d : ComponentDart n A root // tail d.val = v.val} := by
  classical
  exact (componentDartListing (n := n) (A := A) root).sub
    (fun d => tail d.val = v.val)

/-- Number of occurrences of a component vertex as a tail on face `i`.
Every dart belongs to exactly the face-code fiber indexed by its code. -/
noncomputable def faceVertexOccurrenceCount {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (i : Fin faceCount) (v : ComponentVertices n A root) : Nat := by
  classical
  exact ((vertexDartListing v).sub (fun d => faceCode d.val = i)).card

/-- Milestone: summing the occurrences of a component vertex over all faces
recovers its component degree. -/
def face_vertex_occurrences_eq_degree_statement {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) : Prop :=
  listingSum (Listing.fin faceCount)
    (faceVertexOccurrenceCount faceCount faceCode · v) = componentDegree v

/-- The degree-two specialization: each degree-two vertex occurs exactly twice
among all face-boundary dart walks, counting repeated vertex occurrences. -/
def degree_two_face_occurrences_statement {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) : Prop :=
  componentDegree v = 2 →
    listingSum (Listing.fin faceCount)
      (faceVertexOccurrenceCount faceCount faceCode · v) = 2

/-- Summed over every face and every component vertex, the boundary vertex
occurrences are exactly the component darts. -/
def total_face_vertex_occurrences_statement {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount) : Prop :=
  listingSum (componentVertexListing (n := n) (A := A) root)
    (fun v => listingSum (Listing.fin faceCount)
      (faceVertexOccurrenceCount faceCount faceCode · v)) =
        (componentDartListing (n := n) (A := A) root).card

/-- Complete Block 2 incidence milestone: the per-vertex, degree-two, and
global occurrence identities. -/
def block2_face_vertex_incidence_statement {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount) : Prop :=
  (∀ v : ComponentVertices n A root,
    face_vertex_occurrences_eq_degree_statement faceCount faceCode v) ∧
  (∀ v : ComponentVertices n A root,
    degree_two_face_occurrences_statement faceCount faceCode v) ∧
  total_face_vertex_occurrences_statement faceCount faceCode

end Arena.P002Foundations
end Flattened_Arena_FaceVertexIncidenceMilestones

-- Source: Arena.FaceVertexIncidence
section Flattened_Arena_FaceVertexIncidence
                                          

/-! Proofs for Block 2 face-boundary vertex-occurrence counting. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- The outgoing component darts at a vertex are in bijection with its ambient
neighbor listing. -/
theorem vertex_dart_listing_card_eq_degree {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (v : ComponentVertices n A root) :
    (vertexDartListing v).card = componentDegree v := by
  let toDart : {w : Vertex n // A v.val w} →
      {d : ComponentDart n A root // tail d.val = v.val} := fun w =>
    ⟨⟨⟨(v.val, w.val), w.property⟩, v.property⟩, rfl⟩
  let toNeighbor : {d : ComponentDart n A root // tail d.val = v.val} →
      {w : Vertex n // A v.val w} := fun d =>
    ⟨head d.val.val, by
      have ht : tail d.val.val = v.val := d.property
      exact Eq.mp (congrArg (fun x => A x (head d.val.val)) ht)
        d.val.val.property⟩
  have hleft : ∀ w, toNeighbor (toDart w) = w := by
    intro w
    apply Subtype.ext
    rfl
  have hright : ∀ d, toDart (toNeighbor d) = d := by
    intro d
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have ht : tail d.val.val = v.val := d.property
    exact Prod.ext ht.symm rfl
  exact (Listing.card_bij (componentNeighborListing v) (vertexDartListing v)
    toDart toNeighbor hleft hright).symm

/-- Summing face fibers partitions the outgoing darts at a vertex. -/
theorem vertex_dart_occurrences_partition {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) :
    listingSum (Listing.fin faceCount)
      (faceVertexOccurrenceCount faceCount faceCode · v) =
        (vertexDartListing v).card := by
  unfold listingSum faceVertexOccurrenceCount
  exact Listing.sum_fibers (vertexDartListing v) (Listing.fin faceCount)
    (fun d => faceCode d.val)

/-- Each component vertex appears among face-boundary tails exactly as many
times as its degree. -/
theorem face_vertex_occurrences_eq_degree {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) :
    listingSum (Listing.fin faceCount)
      (faceVertexOccurrenceCount faceCount faceCode · v) = componentDegree v := by
  rw [vertex_dart_occurrences_partition]
  exact vertex_dart_listing_card_eq_degree v

/-- A degree-two component vertex occurs exactly twice among all face walks,
with multiplicity by dart position (not merely by distinct vertex). -/
theorem degree_two_face_occurrences {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) :
    componentDegree v = 2 →
    listingSum (Listing.fin faceCount)
      (faceVertexOccurrenceCount faceCount faceCode · v) = 2 := by
  intro hdeg
  rw [face_vertex_occurrences_eq_degree, hdeg]

/-- Summed over all component vertices, the per-vertex incidence counts recover
the total component dart count. This is the total number of face-walk vertex
occurrences, with multiplicity by dart position. -/
theorem total_face_vertex_occurrences {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount) :
    listingSum (componentVertexListing (n := n) (A := A) root)
      (fun v => listingSum (Listing.fin faceCount)
        (faceVertexOccurrenceCount faceCount faceCode · v)) =
          (componentDartListing (n := n) (A := A) root).card := by
  calc
    _ = listingSum (componentVertexListing (n := n) (A := A) root)
          (componentDegree (n := n) (A := A)) := by
        unfold listingSum
        apply congrArg List.sum
        apply List.map_congr_left
        intro v hv
        exact face_vertex_occurrences_eq_degree faceCount faceCode v
    _ = _ := component_degree_sum_eq_dart_card

/-- The named Block 2 per-vertex face-incidence milestones hold. -/
theorem face_vertex_incidence_milestones {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount)
    (v : ComponentVertices n A root) :
    face_vertex_occurrences_eq_degree_statement faceCount faceCode v ∧
      degree_two_face_occurrences_statement faceCount faceCode v := by
  constructor
  · exact face_vertex_occurrences_eq_degree faceCount faceCode v
  · exact degree_two_face_occurrences faceCount faceCode v

/-- All per-vertex and global face-incidence statements in Block 2. -/
theorem block2_face_vertex_incidence {n : Nat}
    {A : Vertex n → Vertex n → Prop} {root : Vertex n}
    (faceCount : Nat) (faceCode : ComponentDart n A root → Fin faceCount) :
    block2_face_vertex_incidence_statement faceCount faceCode := by
  constructor
  · intro v
    exact face_vertex_occurrences_eq_degree faceCount faceCode v
  constructor
  · intro v
    exact degree_two_face_occurrences faceCount faceCode v
  · exact total_face_vertex_occurrences faceCount faceCode

end Arena.P002Foundations
end Flattened_Arena_FaceVertexIncidence

-- Source: Arena.FaceDischarge
section Flattened_Arena_FaceDischarge
                           
                                
                       
                                

/-! Cyclic degree-two spacing and discharging in one component. -/

namespace Arena.P002Foundations

open Arena.Spec

noncomputable section

variable {n : Nat} {A : Vertex n → Vertex n → Prop} {root : Vertex n}

private theorem listing_card_le {α β : Type} (s : Listing α) (t : Listing β)
    (f : α → β) (hf : Function.Injective f) : s.card ≤ t.card := by
  obtain ⟨es, hes, hs⟩ := s.card_toHasFiniteCard
  obtain ⟨et, het, _⟩ := t.card_toHasFiniteCard
  let ds : Fin s.card → α := fun i => Classical.choose (hs i)
  have hds : ∀ i, es (ds i) = i := fun i => Classical.choose_spec (hs i)
  apply fin_injective_le (fun i => et (f (ds i)))
  intro i j hij
  calc
    i = es (ds i) := (hds i).symm
    _ = es (ds j) := congrArg es (hf (het _ _ hij))
    _ = j := hds j

private theorem listing_two_distinct {α : Type} (s : Listing α) (h : 2 ≤ s.card) :
    ∃ a b : α, a ≠ b := by
  obtain ⟨encode, _, hsurj⟩ := s.card_toHasFiniteCard
  obtain ⟨a, ha⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := hsurj ⟨1, by omega⟩
  refine ⟨a, b, ?_⟩
  intro hab
  have he := ha.symm.trans ((congrArg encode hab).trans hb)
  exact Nat.zero_ne_one (congrArg Fin.val he)

theorem degreeTwoAt_iff_componentDegree (v : ComponentVertices n A root) :
    DegreeTwoAt A v.val ↔ componentDegree v = 2 := by
  classical
  let s := componentNeighborListing v
  constructor
  · rintro ⟨a, b, hab, ha, hb, hcover⟩
    let a' : {w : Vertex n // A v.val w} := ⟨a, ha⟩
    let b' : {w : Vertex n // A v.val w} := ⟨b, hb⟩
    let t : Listing {w : Vertex n // A v.val w} := {
      xs := [a', b']
      nd := by
        have hne : a' ≠ b' := fun he => hab (congrArg Subtype.val he)
        simp [hne]
      all := by
        intro w
        rcases hcover w.val w.property with h | h
        · exact List.mem_cons.mpr (Or.inl (Subtype.ext h))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Subtype.ext h)))) }
    exact Listing.card_eq_of_same_type s t
  · intro hcard
    have hs : s.card = 2 := hcard
    obtain ⟨a, b, hab⟩ := listing_two_distinct s (by omega)
    refine ⟨a.val, b.val, fun he => hab (Subtype.ext he), a.property, b.property, ?_⟩
    intro w hw
    let w' : {w : Vertex n // A v.val w} := ⟨w, hw⟩
    by_cases hwa : w = a.val
    · exact Or.inl hwa
    by_cases hwb : w = b.val
    · exact Or.inr hwb
    exfalso
    obtain ⟨enc, hinj, _⟩ := s.card_toHasFiniteCard
    have hencAB : enc a ≠ enc b := fun h => hab (hinj _ _ h)
    have hencWA : enc w' ≠ enc a := fun h => hwa (congrArg Subtype.val (hinj _ _ h))
    have hencWB : enc w' ≠ enc b := fun h => hwb (congrArg Subtype.val (hinj _ _ h))
    have hab' := Fin.val_ne_of_ne hencAB
    have hwa' := Fin.val_ne_of_ne hencWA
    have hwb' := Fin.val_ne_of_ne hencWB
    have ha := (enc a).isLt
    have hb := (enc b).isLt
    have hw := (enc w').isLt
    omega

private theorem component_step_edge (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d) (d : ComponentDart n A root) :
    A (tail d.val) (tail (componentFaceStep hadj.1 rot root hrotTail d).val) := by
  change A (tail d.val) (tail (FaceStep hadj.1 rot d.val))
  rw [faceStep_tail hadj.1 rot hrotTail]
  exact d.val.property

private theorem component_step_two_distinct_tails (hadj : Adj n A)
    (rot : Dart n A → Dart n A) (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root) :
    tail d.val ≠ tail (iterateMap (componentFaceStep hadj.1 rot root hrotTail) 2 d).val := by
  let v : ComponentVertices n A root := ⟨head d.val, Reachable.step d.property d.val.property⟩
  obtain ⟨a, b, hab⟩ := listing_two_distinct (componentNeighborListing v) (hmin v)
  have hx : ∃ x, A (head d.val) x ∧ x ≠ tail d.val := by
    by_cases ha : a.val = tail d.val
    · exact ⟨b.val, b.property, fun hb => hab (Subtype.ext (ha.trans hb.symm))⟩
    · exact ⟨a.val, a.property, ha⟩
  obtain ⟨x, hx, hxt⟩ := hx
  intro h
  apply faceStep_not_backtrack_of_second_neighbor hadj.1 hadj.2 rot hrotCycle d.val x hx hxt
  apply Subtype.ext
  apply Prod.ext
  · exact faceStep_tail hadj.1 rot hrotTail d.val
  · exact (faceStep_tail hadj.1 rot hrotTail (FaceStep hadj.1 rot d.val)).symm.trans h.symm

private theorem triple_iterate_injective {α : Type} {P : α → Prop} (F : α → α)
    (hF : Function.Injective F)
    (hsep : ∀ x, P x → ∀ i, 0 < i → i < 3 → ¬ P (iterateMap F i x)) :
    Function.Injective (fun x : {a // P a} × Fin 3 => iterateMap F x.2.val x.1.val) := by
  have ordered (x y : {a // P a} × Fin 3) (hle : x.2.val ≤ y.2.val)
      (heq : iterateMap F x.2.val x.1.val = iterateMap F y.2.val y.1.val) : x = y := by
    have hsplit : y.2.val = x.2.val + (y.2.val - x.2.val) := by omega
    have hcancel : x.1.val = iterateMap F (y.2.val - x.2.val) y.1.val := by
      apply iterateMap_injective F hF x.2.val
      exact heq.trans ((congrArg (fun k => iterateMap F k y.1.val) hsplit).trans
        (iterateMap_add F x.2.val (y.2.val - x.2.val) y.1.val))
    by_cases hi : x.2.val = y.2.val
    · apply Prod.ext
      · exact Subtype.ext (by simpa [hi, iterateMap] using hcancel)
      · exact Fin.ext hi
    · have hy := y.2.isLt
      exact False.elim (hsep y.1.val y.1.property (y.2.val - x.2.val) (by omega) (by omega)
        (hcancel ▸ x.1.property))
  intro x y heq
  rcases Nat.le_total x.2.val y.2.val with h | h
  · exact ordered x y h heq
  · exact (ordered y x h heq.symm).symm

private def faceDartListing {faceCount : Nat} (faceCode : ComponentDart n A root → Fin faceCount)
    (i : Fin faceCount) : Listing {d : ComponentDart n A root // faceCode d = i} :=
  (componentDartListing root).sub (fun d => faceCode d = i)

private def faceDegreeTwoDartListing {faceCount : Nat}
    (faceCode : ComponentDart n A root → Fin faceCount) (i : Fin faceCount) :
    Listing {d : {x : ComponentDart n A root // faceCode x = i} //
      DegreeTwoAt A (tail d.val.val)} := by
  classical
  exact (faceDartListing faceCode i).sub (fun d => DegreeTwoAt A (tail d.val.val))

/-- Number of degree-two tail occurrences on one face, counted by dart position. -/
def faceDegreeTwoOccurrences {faceCount : Nat}
    (faceCode : ComponentDart n A root → Fin faceCount) (i : Fin faceCount) : Nat :=
  (faceDegreeTwoDartListing faceCode i).card

/-- The three positions starting at each degree-two occurrence are disjoint in
the cyclic boundary, even when the same vertex has several occurrences. -/
theorem face_degree_two_spacing (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (hadjTwo : NoAdjacentDegreeTwo A) (hpathTwo : NoTwoPathDegreeTwo A)
    {faceCount : Nat} (faceCode : ComponentDart n A root → Fin faceCount)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hadj.1 rot) k d.val = e.val)
    (i : Fin faceCount) :
    3 * faceDegreeTwoOccurrences faceCode i ≤ componentFaceBoundaryLength faceCount faceCode i := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  let P := fun d : ComponentDart n A root => DegreeTwoAt A (tail d.val)
  have hedge := component_step_edge (root := root) hadj rot hrotTail
  have hsep : ∀ x, P x → ∀ k, 0 < k → k < 3 → ¬ P (iterateMap F k x) := by
    intro x hx k hpos hlt hk
    have hcase : k = 1 ∨ k = 2 := by omega
    rcases hcase with rfl | rfl
    · exact hadjTwo _ _ (hedge x) hx hk
    · exact hpathTwo _ _ _ (hedge x) (hedge (F x))
        (component_step_two_distinct_tails hadj rot hrotTail hrotCycle hmin x) hx hk
  let s := faceDegreeTwoDartListing faceCode i
  let t := faceDartListing faceCode i
  let f : _ → {d : ComponentDart n A root // faceCode d = i} := fun
      (x : {d : {d : ComponentDart n A root // faceCode d = i} // P d.val} × Fin 3) =>
    ⟨iterateMap F x.2.val x.1.val.val,
      (faceCode_eq_iterate hadj.1 rot root hrotTail faceCode hcode x.2.val x.1.val.val).trans
        x.1.val.property⟩
  have hF := componentFaceStep_injective hadj.1 rot root hrotTail hrotInj
  have hi : Function.Injective f := by
    intro x y hxy
    have h' := triple_iterate_injective (P := P) F hF hsep
      (a₁ := (⟨x.1.val.val, x.1.property⟩, x.2))
      (a₂ := (⟨y.1.val.val, y.1.property⟩, y.2)) (congrArg Subtype.val hxy)
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext (congrArg (fun q : {a // P a} × Fin 3 => q.1.val) h'))
    · exact congrArg (fun q : {a // P a} × Fin 3 => q.2) h'
  have hcard := listing_card_le (s.prod (Listing.fin 3)) t f hi
  rw [Listing.card_prod] at hcard
  change faceDegreeTwoOccurrences faceCode i * 3 ≤ componentFaceBoundaryLength faceCount faceCode i at hcard
  omega

private def degreeTwoDarts (root : Vertex n) :
    Listing {d : ComponentDart n A root // DegreeTwoAt A (tail d.val)} := by
  classical
  exact (componentDartListing root).sub (fun d => DegreeTwoAt A (tail d.val))

private def degreeTwoVertices (root : Vertex n) :
    Listing {v : ComponentVertices n A root // DegreeTwoAt A v.val} := by
  classical
  exact (componentVertexListing root).sub (fun v => DegreeTwoAt A v.val)

/-- Number of degree-two vertices in the specified component. -/
def componentDegreeTwoCount (root : Vertex n) (A : Vertex n → Vertex n → Prop) : Nat :=
  (degreeTwoVertices (A := A) root).card

private theorem degree_two_face_fibers {faceCount : Nat}
    (faceCode : ComponentDart n A root → Fin faceCount) :
    listingSum (Listing.fin faceCount) (faceDegreeTwoOccurrences faceCode) =
      (degreeTwoDarts (A := A) root).card := by
  classical
  let s := degreeTwoDarts (A := A) root
  let code := fun d : {d : ComponentDart n A root // DegreeTwoAt A (tail d.val)} => faceCode d.val
  have hfiber := Listing.sum_fibers s (Listing.fin faceCount) code
  have hcard i : faceDegreeTwoOccurrences faceCode i = (s.sub (fun x => code x = i)).card := by
    apply Listing.card_bij (faceDegreeTwoDartListing faceCode i) (s.sub (fun x => code x = i))
      (fun d => ⟨⟨d.val.val, d.property⟩, d.val.property⟩)
      (fun d => ⟨⟨d.val.val, d.property⟩, d.val.property⟩) <;>
      (intro d; apply Subtype.ext; rfl)
  unfold listingSum
  rw [show (Listing.fin faceCount).xs.map (faceDegreeTwoOccurrences faceCode) =
       (Listing.fin faceCount).xs.map (fun i => (s.sub (fun x => code x = i)).card) from
       List.map_congr_left fun i _ => hcard i]
  exact hfiber

private theorem degree_two_vertex_fibers :
    (degreeTwoDarts (A := A) root).card = 2 * componentDegreeTwoCount root A := by
  classical
  let s := degreeTwoDarts (A := A) root
  let t := degreeTwoVertices (A := A) root
  let src : {d : ComponentDart n A root // DegreeTwoAt A (tail d.val)} →
      {v : ComponentVertices n A root // DegreeTwoAt A v.val} :=
    fun d => ⟨⟨tail d.val.val, d.val.property⟩, d.property⟩
  have hcard (v : {v : ComponentVertices n A root // DegreeTwoAt A v.val}) :
      (s.sub (fun x => src x = v)).card = 2 := by
    calc
      _ = (vertexDartListing v.val).card := by
        apply Listing.card_bij (s.sub (fun x => src x = v)) (vertexDartListing v.val)
          (fun d => ⟨d.val.val, congrArg (fun y => y.val.val) d.property⟩)
          (fun d => ⟨⟨d.val, d.property.symm ▸ v.property⟩,
            Subtype.ext (Subtype.ext d.property)⟩) <;>
          (intro d; apply Subtype.ext; rfl)
      _ = componentDegree v.val := vertex_dart_listing_card_eq_degree v.val
      _ = 2 := (degreeTwoAt_iff_componentDegree v.val).mp v.property
  have hfiber := Listing.sum_fibers s t src
  have hmaps : t.xs.map (fun v => (s.sub (fun x => src x = v)).card) = t.xs.map (fun _ => 2) :=
    List.map_congr_left fun v _ => hcard v
  rw [hmaps, List.map_const', List.sum_replicate_nat] at hfiber
  change t.card * 2 = s.card at hfiber
  show s.card = 2 * t.card
  omega

/-- Each degree-two vertex contributes exactly two to the total face incidence
count. The same dart listing is partitioned, once by face and once by vertex. -/
theorem sum_face_degree_two_occurrences {faceCount : Nat}
    (faceCode : ComponentDart n A root → Fin faceCount) :
    listingSum (Listing.fin faceCount) (faceDegreeTwoOccurrences faceCode) =
      2 * componentDegreeTwoCount root A :=
  (degree_two_face_fibers faceCode).trans degree_two_vertex_fibers

private theorem degree_sum_add_degree_two_count
    (hsub : Subcubic n A) (hmin : component_min_degree_two (A := A) (root := root)) :
    listingSum (componentVertexListing (A := A) root) componentDegree +
      componentDegreeTwoCount root A = 3 * (componentVertexListing (A := A) root).card := by
  classical
  unfold componentDegreeTwoCount degreeTwoVertices listingSum
  rw [Listing.card_sub]
  unfold Listing.card
  generalize (componentVertexListing (A := A) root).xs = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hmin' := hmin v
    have hmax := component_degree_le_three hsub v
    by_cases h : DegreeTwoAt A v.val
    · have hdeg := (degreeTwoAt_iff_componentDegree v).mp h
      simp [h, hdeg]
      omega
    · have hdeg : componentDegree v = 3 := by
        have hne : componentDegree v ≠ 2 := fun he => h ((degreeTwoAt_iff_componentDegree v).mpr he)
        omega
      simp [h, hdeg]
      omega

private theorem listing_sum_const_add_le {α : Type} (s : Listing α) (f g : α → Nat)
    (c : Nat) (h : ∀ x, c + f x ≤ g x) : c * s.card + listingSum s f ≤ listingSum s g := by
  unfold listingSum Listing.card
  induction s.xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    have hx := h x
    omega

/-- In a minimum-degree-two subcubic component with no short cycles, neither
adjacent degree-two vertices nor degree-two endpoints of a two-edge path, the
Euler deficit forces a seven-dart face with two degree-two occurrences. These
are distinct *darts*; simplicity of the boundary is not used here. -/
theorem exceptional_seven_face_exists
    (hadj : Adj n A) (hsub : Subcubic n A) (hshort : NoShortCycles n A)
    (rot : Dart n A → Dart n A) (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (hadjTwo : NoAdjacentDegreeTwo A) (hpathTwo : NoTwoPathDegreeTwo A)
    {vertexCount edgeCount faceCount : Nat}
    (hvertices : HasFiniteCard (ComponentVertices n A root) vertexCount)
    (hedges : HasFiniteCard (ComponentEdge n A root) edgeCount)
    (faceCode : ComponentDart n A root → Fin faceCount)
    (hcover : ∀ i, ∃ d, faceCode d = i)
    (hcode : ∀ d e, faceCode d = faceCode e ↔
      ∃ k, iterateMap (FaceStep hadj.1 rot) k d.val = e.val)
    (heuler : vertexCount + faceCount = edgeCount + 2) :
    ∃ d e : ComponentDart n A root,
      componentFacePeriod hadj.1 rot root hrotTail hrotInj d = 7 ∧ d ≠ e ∧
      (∃ k, iterateMap (FaceStep hadj.1 rot) k d.val = e.val) ∧
      DegreeTwoAt A (tail d.val) ∧ DegreeTwoAt A (tail e.val) := by
  apply Classical.byContradiction
  intro hmissing
  let L := componentFaceBoundaryLength faceCount faceCode
  let N₂ := faceDegreeTwoOccurrences faceCode
  -- If the exceptional face is absent, every face has nonnegative final charge.
  have hface (i : Fin faceCount) : 6 + N₂ i ≤ L i := by
    obtain ⟨r, hr⟩ := hcover i
    have hlower := (face_boundary_ge_seven hadj rot hrotTail hrotInj hrotCycle hshort
      faceCount faceCode hcode hmin).2 i r hr
    change 7 ≤ L i at hlower
    by_cases hseven : L i = 7
    · have hbound : N₂ i ≤ 1 := by
        apply Classical.byContradiction
        intro hbad
        have htwo : 2 ≤ (faceDegreeTwoDartListing faceCode i).card := by
          change ¬ N₂ i ≤ 1 at hbad
          change 2 ≤ N₂ i
          omega
        obtain ⟨d, e, hne⟩ := listing_two_distinct (faceDegreeTwoDartListing faceCode i) htwo
        have hd := d.val.property
        have he := e.val.property
        have hp := component_faceCode_boundary_length_eq_period hadj.1 rot root hrotTail
          hrotInj faceCount faceCode hcode i d.val.val hd
        exact hmissing ⟨d.val.val, e.val.val, hp.symm.trans hseven,
          fun h => hne (Subtype.ext (Subtype.ext h)),
          (hcode _ _).mp (hd.trans he.symm), d.property, e.property⟩
      omega
    · have hspace := face_degree_two_spacing hadj rot hrotTail hrotInj hrotCycle hmin
        hadjTwo hpathTwo faceCode hcode i
      change 3 * N₂ i ≤ L i at hspace
      omega
  -- Summed face charges: perimeter is twice the edge count, and each degree-two
  -- vertex receives one unit at each of its two occurrences.
  have hfaces := listing_sum_const_add_le (Listing.fin faceCount) N₂ L 6 hface
  have hfc : (Listing.fin faceCount).card = faceCount := List.length_finRange
  rw [hfc] at hfaces
  have hparts : listingSum (Listing.fin faceCount) L = 2 * edgeCount :=
    (component_face_boundary_sum_eq_dart_card faceCount faceCode).trans
      (component_dart_card_eq_two_mul_plane_edgeCount hadj.1 hadj.2 edgeCount hedges)
  have htransfers : listingSum (Listing.fin faceCount) N₂ = 2 * componentDegreeTwoCount root A :=
    sum_face_degree_two_occurrences faceCode
  rw [hparts, htransfers] at hfaces
  -- At degrees two and three, exactly two transferred units per degree-two
  -- vertex cancel all initial vertex charge. Eliminate this transfer count
  -- using the degree sum; the Euler charge identity is then contradictory.
  have hvertex := degree_sum_add_degree_two_count hsub hmin
  have hvc : (componentVertexListing (A := A) root).card = vertexCount :=
    hasFiniteCard_unique (componentVertex_hasFiniteCard root) hvertices
  rw [hvc, component_degree_sum_eq_twice_edge_count hadj.1 hadj.2 edgeCount hedges] at hvertex
  have hcharge := euler_integer_charge_identity vertexCount edgeCount faceCount heuler
  omega

end

end Arena.P002Foundations
end Flattened_Arena_FaceDischarge

-- Source: Arena.FaceSevenCycle
section Flattened_Arena_FaceSevenCycle
                           
                                

/-! Geometry of a length-seven face and normalization of its degree-two pair. -/

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

/-- Any two distinct positions of a seven-cycle are at most three steps apart
in one of the two forward directions. -/
theorem seven_short_gap {i j : Fin 7} (h : i ≠ j) :
    (j = i + 1 ∨ j = i + 2 ∨ j = i + 3) ∨
    (i = j + 1 ∨ i = j + 2 ∨ i = j + 3) :=
  (show ∀ a b : Fin 7, a ≠ b →
    (b = a + 1 ∨ b = a + 2 ∨ b = a + 3) ∨
    (a = b + 1 ∨ a = b + 2 ∨ a = b + 3) by decide) i j h

private theorem seven_add_assoc : ∀ i j k : Fin 7, (i + j) + k = i + (j + k) := by
  decide

private theorem seven_add_one_one : ∀ i : Fin 7, (i + 1) + 1 = i + 2 := by
  decide

private theorem seven_add_two_one : ∀ i : Fin 7, (i + 2) + 1 = i + 3 := by
  decide

private theorem seven_add_zero : ∀ i : Fin 7, i + 0 = i := by
  decide

private theorem seven_add_inj (i : Fin 7) : Function.Injective (fun j : Fin 7 => i + j) := by
  intro j k h
  exact (show ∀ a b c : Fin 7, a + b = a + c → b = c by decide) i j k h

private theorem arenaFlat_FaceSevenCycle_edge_ne (hadj : Adj n A) {u w : Vertex n} (h : A u w) : u ≠ w := by
  intro heq
  subst w
  exact hadj.2 u h

private theorem seven_v_ne (v : Fin 7 → Vertex n) (hinj : Function.Injective v)
    (i : Fin 7) {a b : Fin 7} (hne : a ≠ b) : v (i + a) ≠ v (i + b) :=
  fun h => hne (seven_add_inj i (hinj h))

/-- A seven-cycle in a graph of girth at least seven has no chords. -/
theorem seven_chordless (hadj : Adj n A) (hshort : NoShortCycles n A)
    (v : Fin 7 → Vertex n) (hinj : Function.Injective v)
    (hedge : ∀ i, A (v i) (v (i + 1))) :
    ∀ i j, A (v i) (v j) → j = i + 1 ∨ i = j + 1 := by
  have htwo (i : Fin 7) : ¬ A (v i) (v (i + 2)) := by
    intro e
    have e₀ := hedge i
    have e₁ : A (v (i + 1)) (v (i + 2)) := by simpa [seven_add_one_one] using hedge (i + 1)
    have h₂₀ : v (i + 2) ≠ v i := by
      simpa [seven_add_zero] using seven_v_ne v hinj i (a := 2) (b := 0) (by decide)
    exact hshort.1 _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) (arenaFlat_FaceSevenCycle_edge_ne hadj e₁) h₂₀
      ⟨e₀, e₁, hadj.1 _ _ e⟩
  have hthree (i : Fin 7) : ¬ A (v i) (v (i + 3)) := by
    intro e
    have e₀ := hedge i
    have e₁ : A (v (i + 1)) (v (i + 2)) := by simpa [seven_add_one_one] using hedge (i + 1)
    have e₂ : A (v (i + 2)) (v (i + 3)) := by simpa [seven_add_two_one] using hedge (i + 2)
    have h₀₂ : v i ≠ v (i + 2) := by
      simpa [seven_add_zero] using seven_v_ne v hinj i (a := 0) (b := 2) (by decide)
    have h₁₃ := seven_v_ne v hinj i (a := 1) (b := 3) (by decide)
    exact hshort.2.1 _ _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) h₀₂ (arenaFlat_FaceSevenCycle_edge_ne hadj e)
      (arenaFlat_FaceSevenCycle_edge_ne hadj e₁) h₁₃ (arenaFlat_FaceSevenCycle_edge_ne hadj e₂) ⟨e₀, e₁, e₂, hadj.1 _ _ e⟩
  intro i j e
  have hij : i ≠ j := fun h => arenaFlat_FaceSevenCycle_edge_ne hadj e (congrArg v h)
  rcases seven_short_gap hij with (h | h | h) | (h | h | h)
  · exact Or.inl h
  · subst j; exact (htwo i e).elim
  · subst j; exact (hthree i e).elim
  · exact Or.inr h
  · subst i; exact (htwo j (hadj.1 _ _ e)).elim
  · subst i; exact (hthree j (hadj.1 _ _ e)).elim

/-- Two distinct positions on a seven-cycle cannot have the same neighbor
outside the cycle: the shorter boundary arc would close a cycle of length 3–5. -/
theorem seven_no_shared_outside (hadj : Adj n A) (hshort : NoShortCycles n A)
    (v : Fin 7 → Vertex n) (hinj : Function.Injective v)
    (hedge : ∀ i, A (v i) (v (i + 1))) :
    ∀ i j w, i ≠ j → (∀ k, w ≠ v k) → A (v i) w → A (v j) w → False := by
  have forward (i j : Fin 7) (w : Vertex n)
      (hgap : j = i + 1 ∨ j = i + 2 ∨ j = i + 3)
      (hout : ∀ k, w ≠ v k) (hleft : A (v i) w) (hright : A (v j) w) : False := by
    have e₀ := hedge i
    have e₁ : A (v (i + 1)) (v (i + 2)) := by simpa [seven_add_one_one] using hedge (i + 1)
    have e₂ : A (v (i + 2)) (v (i + 3)) := by simpa [seven_add_two_one] using hedge (i + 2)
    have h₀₂ : v i ≠ v (i + 2) := by
      simpa [seven_add_zero] using seven_v_ne v hinj i (a := 0) (b := 2) (by decide)
    have h₀₃ : v i ≠ v (i + 3) := by
      simpa [seven_add_zero] using seven_v_ne v hinj i (a := 0) (b := 3) (by decide)
    have h₁₃ := seven_v_ne v hinj i (a := 1) (b := 3) (by decide)
    have hclose := hadj.1 _ _ hleft
    rcases hgap with h | h | h <;> subst j
    · exact hshort.1 _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) (hout _).symm (hout _) ⟨e₀, hright, hclose⟩
    · exact hshort.2.1 _ _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) h₀₂ (hout _).symm
        (arenaFlat_FaceSevenCycle_edge_ne hadj e₁) (hout _).symm (hout _).symm ⟨e₀, e₁, hright, hclose⟩
    · exact hshort.2.2.1 _ _ _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) h₀₂ h₀₃ (hout _).symm
        (arenaFlat_FaceSevenCycle_edge_ne hadj e₁) h₁₃ (hout _).symm (arenaFlat_FaceSevenCycle_edge_ne hadj e₂) (hout _).symm
        (hout _).symm ⟨e₀, e₁, e₂, hright, hclose⟩
  intro i j w hne hout hi hj
  rcases seven_short_gap hne with h | h
  · exact forward i j w h hout hi hj
  · exact forward j i w h hout hj hi

/-- A nonbacktracking cyclic walk of length seven in a triangle-free graph
has no repeated vertices. -/
theorem seven_walk_injective (hadj : Adj n A) (hshort : NoShortCycles n A)
    (v : Fin 7 → Vertex n) (hedge : ∀ i, A (v i) (v (i + 1)))
    (hback : ∀ i, v i ≠ v (i + 2)) : Function.Injective v := by
  have hthree (i : Fin 7) : v i ≠ v (i + 3) := by
    intro h
    have e₀ := hedge i
    have e₁ : A (v (i + 1)) (v (i + 2)) := by simpa [seven_add_one_one] using hedge (i + 1)
    have e₂ : A (v (i + 2)) (v (i + 3)) := by simpa [seven_add_two_one] using hedge (i + 2)
    rw [← h] at e₂
    exact hshort.1 _ _ _ (arenaFlat_FaceSevenCycle_edge_ne hadj e₀) (arenaFlat_FaceSevenCycle_edge_ne hadj e₁) (arenaFlat_FaceSevenCycle_edge_ne hadj e₂)
      ⟨e₀, e₁, e₂⟩
  intro i j h
  by_cases hne : i = j
  · exact hne
  exfalso
  rcases seven_short_gap hne with (hgap | hgap | hgap) | (hgap | hgap | hgap)
  · subst j; exact arenaFlat_FaceSevenCycle_edge_ne hadj (hedge i) h
  · subst j; exact hback i h
  · subst j; exact hthree i h
  · subst i; exact arenaFlat_FaceSevenCycle_edge_ne hadj (hedge j) h.symm
  · subst i; exact hback j h.symm
  · subst i; exact hthree j h.symm

/-- Distinct degree-two vertices on a seven-cycle may be rotated to indices
zero and three under the two local degree-two exclusions. -/
theorem seven_normalize_degree_two (v : Fin 7 → Vertex n) (hinj : Function.Injective v)
    (hedge : ∀ i, A (v i) (v (i + 1)))
    (hadjTwo : NoAdjacentDegreeTwo A) (hpathTwo : NoTwoPathDegreeTwo A)
    {i j : Fin 7} (hij : i ≠ j) (hi : DegreeTwoAt A (v i)) (hj : DegreeTwoAt A (v j)) :
    ∃ w : Fin 7 → Vertex n, Function.Injective w ∧ (∀ k, A (w k) (w (k + 1))) ∧
      DegreeTwoAt A (w 0) ∧ DegreeTwoAt A (w 3) := by
  have rotate (a : Fin 7) (ha : DegreeTwoAt A (v a)) (hb : DegreeTwoAt A (v (a + 3))) :
      ∃ w : Fin 7 → Vertex n, Function.Injective w ∧ (∀ k, A (w k) (w (k + 1))) ∧
        DegreeTwoAt A (w 0) ∧ DegreeTwoAt A (w 3) := by
    refine ⟨fun k => v (a + k), fun _ _ h => seven_add_inj a (hinj h), ?_, ?_, hb⟩
    · intro k
      simpa [seven_add_assoc] using hedge (a + k)
    · simpa [seven_add_zero] using ha
  have rejectTwo (a b : Fin 7) (hab : a ≠ b) (hgap : b = a + 2)
      (ha : DegreeTwoAt A (v a)) (hb : DegreeTwoAt A (v b)) : False := by
    have en := hedge (a + 1)
    rw [seven_add_one_one, ← hgap] at en
    exact hpathTwo _ _ _ (hedge a) en (fun h => hab (hinj h)) ha hb
  rcases seven_short_gap hij with (h | h | h) | (h | h | h)
  · subst j; exact (hadjTwo _ _ (hedge i) hi hj).elim
  · exact (rejectTwo i j hij h hi hj).elim
  · subst j; exact rotate i hi hj
  · subst i; exact (hadjTwo _ _ (hedge j) hj hi).elim
  · exact (rejectTwo j i hij.symm h hj hi).elim
  · subst i; exact rotate j hj hi

private theorem second_neighbor_for_face {root : Vertex n}
    (v : ComponentVertices n A root) (hdeg : 2 ≤ componentDegree v) (u : Vertex n) :
    ∃ w, A v.val w ∧ w ≠ u := by
  let s := componentNeighborListing v
  have hcard : 2 ≤ s.card := hdeg
  let i₀ : Fin s.card := ⟨0, by omega⟩
  let i₁ : Fin s.card := ⟨1, by omega⟩
  obtain ⟨encode, _, hsurj⟩ := Listing.card_toHasFiniteCard s
  obtain ⟨a, ha⟩ := hsurj i₀
  obtain ⟨b, hb⟩ := hsurj i₁
  have hab : a.val ≠ b.val := by
    intro h
    have he : i₀ = i₁ := ha.symm.trans ((congrArg encode (Subtype.ext h)).trans hb)
    exact Nat.zero_ne_one (congrArg Fin.val he)
  by_cases he : a.val = u
  · exact ⟨b.val, b.property, fun h => hab (he.trans h.symm)⟩
  · exact ⟨a.val, a.property, he⟩

private theorem face_component_two_step_tail_ne {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root) :
    let F := componentFaceStep hadj.1 rot root hrotTail
    tail d.val ≠ tail (F (F d)).val := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  let v : ComponentVertices n A root := ⟨head d.val, Reachable.step d.property d.val.2⟩
  obtain ⟨w, hw, hne⟩ := second_neighbor_for_face v (hmin v) (tail d.val)
  have hno := faceStep_not_backtrack_of_second_neighbor hadj.1 hadj.2 rot hrotCycle d.val w hw hne
  change tail d.val ≠ tail (F (F d)).val
  intro he
  apply hno
  change (F d).val = reverseDart hadj.1 d.val
  apply Subtype.ext
  apply Prod.ext
  · exact faceStep_tail hadj.1 rot hrotTail d.val
  · have hstep : tail (F (F d)).val = head (F d).val := faceStep_tail hadj.1 rot hrotTail (F d).val
    exact hstep.symm.trans he.symm

private theorem component_face_seven_mod {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d e, rot d = rot e → d = e)
    (d : ComponentDart n A root)
    (hp : componentFacePeriod hadj.1 rot root hrotTail hrotInj d = 7) (k : Nat) :
    let F := componentFaceStep hadj.1 rot root hrotTail
    iterateMap F (k % 7) d = iterateMap F k d := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  have h : iterateMap F (k % componentFacePeriod hadj.1 rot root hrotTail hrotInj d) d =
      iterateMap F k d :=
    iterateMap_mod_period F (componentFaceReturns hadj.1 rot root hrotTail hrotInj) d k
  rwa [hp] at h

/-- The first seven tails of a seven-face, in forward orbit order, are
pairwise distinct and cyclically adjacent. -/
theorem face_seven_tail_cycle {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d e, rot d = rot e → d = e)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hshort : NoShortCycles n A)
    (hmin : component_min_degree_two (A := A) (root := root))
    (d : ComponentDart n A root)
    (hp : componentFacePeriod hadj.1 rot root hrotTail hrotInj d = 7) :
    let F := componentFaceStep hadj.1 rot root hrotTail
    let v : Fin 7 → Vertex n := fun i => faceOrbitTail F d i.val
    Function.Injective v ∧ ∀ i, A (v i) (v (i + 1)) := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  let v : Fin 7 → Vertex n := fun i => faceOrbitTail F d i.val
  have hstep (x : ComponentDart n A root) : A (tail x.val) (tail (F x).val) := by
    change A (tail x.val) (tail (FaceStep hadj.1 rot x.val))
    rw [faceStep_tail hadj.1 rot hrotTail]
    exact x.val.property
  have hnostep (x : ComponentDart n A root) : tail x.val ≠ tail (F (F x)).val :=
    face_component_two_step_tail_ne hadj rot hrotTail hrotCycle hmin x
  have hmod (k : Nat) : faceOrbitTail F d (k % 7) = faceOrbitTail F d k :=
    congrArg (fun x : ComponentDart n A root => tail x.val)
      (component_face_seven_mod hadj rot hrotTail hrotInj d hp k)
  have h₁ (i : Fin 7) : v (i + 1) = faceOrbitTail F d (i.val + 1) := hmod _
  have h₂ (i : Fin 7) : v (i + 2) = faceOrbitTail F d (i.val + 2) := hmod _
  have hedge (i : Fin 7) : A (v i) (v (i + 1)) := by
    rw [h₁]
    exact faceOrbit_edge F hstep d i.val
  have hback (i : Fin 7) : v i ≠ v (i + 2) := by
    rw [h₂]
    exact faceOrbit_no_backtrack F hnostep d i.val
  exact ⟨seven_walk_injective hadj hshort v hedge hback, hedge⟩

/-- Normalize a seven-face with two distinct degree-two darts to a cyclic
vertex indexing with the two degree-two vertices at zero and three. -/
theorem face_seven_cycle_degree_two {root : Vertex n}
    (hadj : Adj n A) (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hrotInj : ∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂)
    (hrotCycle : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hshort : NoShortCycles n A)
    (hmin : component_min_degree_two (A := A) (root := root))
    (hadjTwo : NoAdjacentDegreeTwo A) (hpathTwo : NoTwoPathDegreeTwo A)
    (d e : ComponentDart n A root)
    (hp : componentFacePeriod hadj.1 rot root hrotTail hrotInj d = 7)
    (hde : d ≠ e) (hsame : ∃ k, iterateMap (FaceStep hadj.1 rot) k d.val = e.val)
    (hd : DegreeTwoAt A (tail d.val)) (he : DegreeTwoAt A (tail e.val)) :
    ∃ v : Fin 7 → Vertex n, Function.Injective v ∧ (∀ i, A (v i) (v (i + 1))) ∧
      DegreeTwoAt A (v 0) ∧ DegreeTwoAt A (v 3) := by
  let F := componentFaceStep hadj.1 rot root hrotTail
  let v : Fin 7 → Vertex n := fun i => faceOrbitTail F d i.val
  obtain ⟨hinj, hedge⟩ := face_seven_tail_cycle hadj rot hrotTail hrotInj hrotCycle hshort hmin d hp
  obtain ⟨k, hk⟩ := hsame
  have hke : iterateMap F k d = e :=
    Subtype.ext ((componentFaceStep_iterate_val hadj.1 rot root hrotTail k d).trans hk)
  let i : Fin 7 := ⟨k % 7, Nat.mod_lt _ (by decide)⟩
  have hi : iterateMap F i.val d = e :=
    (component_face_seven_mod hadj rot hrotTail hrotInj d hp k).trans hke
  have hne : (0 : Fin 7) ≠ i := by
    intro h
    have heq := (congrArg (fun j : Fin 7 => iterateMap F j.val d) h).trans hi
    exact hde heq
  have hvi : v i = tail e.val := congrArg (fun x : ComponentDart n A root => tail x.val) hi
  exact seven_normalize_degree_two v hinj hedge hadjTwo hpathTwo hne hd (hvi ▸ he)

end Arena.P002Foundations
end Flattened_Arena_FaceSevenCycle

-- Source: Arena.PalettePath
section Flattened_Arena_PalettePath
                                

/-! Distinct endpoint pairs for a three-vertex path on a linear palette. -/

namespace Arena.P002Foundations

private theorem far_flip {x y : Fin 10} (h : FarTwo x y) : FarTwo y x :=
  h.elim Or.inr Or.inl

private theorem four_far {P : Fin 10 → Prop} (hP : PaletteChoices 4 P) (y : Fin 10) :
    ∃ x, P x ∧ FarTwo x y := by
  classical
  obtain ⟨a, ha, hmem⟩ := hP
  apply Classical.byContradiction
  intro hnone
  have hnear (i : Fin 4) : ¬ FarTwo (a i) y := fun h => hnone ⟨a i, hmem i, h⟩
  let f (i : Fin 4) : Fin 3 := ⟨(a i).val + 1 - y.val, by
    have hi := hnear i
    unfold FarTwo at hi
    omega⟩
  apply no_injective_fin_succ 3 f
  intro i j hij
  have hv := congrArg Fin.val hij
  change (a i).val + 1 - y.val = (a j).val + 1 - y.val at hv
  have hi := hnear i
  have hj := hnear j
  unfold FarTwo at hi hj
  exact ha (Fin.ext (by omega))

private theorem four_avoid {P : Fin 10 → Prop} (hP : PaletteChoices 4 P)
    (d : Fin 3 → Fin 10) : ∃ x, P x ∧ ∀ i, x ≠ d i := by
  classical
  obtain ⟨a, ha, hmem⟩ := hP
  apply Classical.byContradiction
  intro hnone
  have hcover (i : Fin 4) : ∃ j, a i = d j := by
    apply Classical.byContradiction
    intro h
    exact hnone ⟨a i, hmem i, fun j hj => h ⟨j, hj⟩⟩
  let f (i : Fin 4) : Fin 3 := Classical.choose (hcover i)
  apply no_injective_fin_succ 3 f
  intro i j hij
  apply ha
  calc
    a i = d (f i) := Classical.choose_spec (hcover i)
    _ = d (f j) := congrArg d hij
    _ = a j := (Classical.choose_spec (hcover j)).symm

private theorem four_two_avoid {P : Fin 10 → Prop} (hP : PaletteChoices 4 P)
    (p q : Fin 10) : ∃ x z, P x ∧ P z ∧ x ≠ z ∧ x ≠ p ∧ x ≠ q ∧ z ≠ p ∧ z ≠ q := by
  let d (r : Fin 10) : Fin 3 → Fin 10 := Fin.cases p (Fin.cases q (fun _ => r))
  obtain ⟨x, hx, hxout⟩ := four_avoid hP (d p)
  obtain ⟨z, hz, hzout⟩ := four_avoid hP (d x)
  exact ⟨x, z, hx, hz, (hzout 2).symm, hxout 0, hxout 1, hzout 0, hzout 1⟩

private theorem center_gap {Q : Fin 10 → Prop} (hQ : PaletteChoices 3 Q) :
    ∃ u v, Q u ∧ Q v ∧ u.val + 2 ≤ v.val := by
  classical
  obtain ⟨a, ha, hmem⟩ := hQ
  apply Classical.byContradiction
  intro hnone
  have hnear (i j : Fin 3) : ¬ FarTwo (a i) (a j) := fun h =>
    h.elim (fun h' => hnone ⟨a i, a j, hmem i, hmem j, h'⟩)
      (fun h' => hnone ⟨a j, a i, hmem j, hmem i, h'⟩)
  have hne (i j : Fin 3) (h : i ≠ j) : (a i).val ≠ (a j).val :=
    fun heq => h (ha (Fin.ext heq))
  have hn01 := hne 0 1 (by decide)
  have hn02 := hne 0 2 (by decide)
  have hn12 := hne 1 2 (by decide)
  have h01 := hnear 0 1
  have h02 := hnear 0 2
  have h12 := hnear 1 2
  unfold FarTwo at h01 h02 h12
  omega

private theorem common_band_eq {u v x z : Fin 10} (hgap : u.val + 2 ≤ v.val)
    (hxu : ¬ FarTwo x u) (hxv : ¬ FarTwo x v)
    (hzu : ¬ FarTwo z u) (hzv : ¬ FarTwo z v) : x = z := by
  unfold FarTwo at hxu hxv hzu hzv
  exact Fin.ext (by omega)

private theorem two_far_some_center {P Q : Fin 10 → Prop}
    (hP : PaletteChoices 4 P) (hQ : PaletteChoices 3 Q) :
    ∃ x y z, P x ∧ Q y ∧ P z ∧ FarTwo x y ∧ FarTwo z y ∧ x ≠ z := by
  classical
  obtain ⟨u, v, hu, hv, hgap⟩ := center_gap hQ
  obtain ⟨p, hp, hpu⟩ := four_far hP u
  obtain ⟨q, hq, hqv⟩ := four_far hP v
  obtain ⟨x, z, hx, hz, hxz, hxp, hxq, hzp, hzq⟩ := four_two_avoid hP p q
  apply Classical.byContradiction
  intro hnone
  have hnear_u (w : Fin 10) (hw : P w) (hne : w ≠ p) : ¬ FarTwo w u :=
    fun h => hnone ⟨w, u, p, hw, hu, hp, h, hpu, hne⟩
  have hnear_v (w : Fin 10) (hw : P w) (hne : w ≠ q) : ¬ FarTwo w v :=
    fun h => hnone ⟨w, v, q, hw, hv, hq, h, hqv, hne⟩
  exact hxz (common_band_eq hgap (hnear_u x hx hxp) (hnear_v x hx hxq)
    (hnear_u z hz hzp) (hnear_v z hz hzq))

/-- The first three slots encode the (possibly clipped) closed band; the
fourth encodes its complement, when that contributes a single color. -/
private def centerSlot (y x : Fin 10) : Fin 4 :=
  ⟨if x.val + 2 ≤ y.val ∨ y.val + 2 ≤ x.val then 3 else x.val + 1 - y.val, by
    split
    · decide
    · omega⟩

private theorem centerSlot_inj {p y x z : Fin 10} (hx : FarTwo x y → x = p)
    (hz : FarTwo z y → z = p) (h : centerSlot y x = centerSlot y z) : x = z := by
  have hv := congrArg Fin.val h
  by_cases hxf : FarTwo x y <;> by_cases hzf : FarTwo z y
  · exact (hx hxf).trans (hz hzf).symm
  · unfold FarTwo at hxf hzf
    simp only [centerSlot, ite_eq_left hxf, ite_eq_right hzf] at hv
    omega
  · unfold FarTwo at hxf hzf
    simp only [centerSlot, ite_eq_right hxf, ite_eq_left hzf] at hv
    omega
  · unfold FarTwo at hxf hzf
    simp only [centerSlot, ite_eq_right hxf, ite_eq_right hzf] at hv
    exact Fin.ext (by omega)

private theorem center_saturation {P : Fin 10 → Prop} (hP : PaletteChoices 4 P)
    {p y : Fin 10} (honly : ∀ x, P x → FarTwo x y → x = p) {z : Fin 10}
    (hz : FarTwo z y → z = p) : P z := by
  classical
  obtain ⟨a, ha, hmem⟩ := hP
  apply Classical.byContradiction
  intro hnone
  have hne (i : Fin 4) : centerSlot y (a i) ≠ centerSlot y z := fun h =>
    hnone (centerSlot_inj (honly (a i) (hmem i)) hz h ▸ hmem i)
  let f (i : Fin 4) : Fin 3 := eraseFin (centerSlot y z) (centerSlot y (a i)) (hne i)
  apply no_injective_fin_succ 3 f
  intro i j hij
  exact ha (centerSlot_inj (honly (a i) (hmem i)) (honly (a j) (hmem j))
    (eraseFin_injective (centerSlot y z) (hne i) (hne j) hij))

/-- Four, three, and four available labels on a three-vertex path yield
two feasible colorings with different ordered endpoint pairs. -/
theorem palette_path_two_endpoint_pairs {P Q R : Fin 10 → Prop}
    (hP : PaletteChoices 4 P) (hQ : PaletteChoices 3 Q) (hR : PaletteChoices 4 R) :
    ∃ x₁ y₁ z₁ x₂ y₂ z₂,
      (P x₁ ∧ Q y₁ ∧ R z₁ ∧ FarTwo x₁ y₁ ∧ FarTwo y₁ z₁ ∧ x₁ ≠ z₁) ∧
      (P x₂ ∧ Q y₂ ∧ R z₂ ∧ FarTwo x₂ y₂ ∧ FarTwo y₂ z₂ ∧ x₂ ≠ z₂) ∧
      (x₁, z₁) ≠ (x₂, z₂) := by
  classical
  let Valid (x y z : Fin 10) :=
    P x ∧ Q y ∧ R z ∧ FarTwo x y ∧ FarTwo y z ∧ x ≠ z
  change ∃ x₁ y₁ z₁ x₂ y₂ z₂,
    Valid x₁ y₁ z₁ ∧ Valid x₂ y₂ z₂ ∧ (x₁, z₁) ≠ (x₂, z₂)
  by_cases hall : ∀ y, Q y → ∃ x z, Valid x y z
  · obtain ⟨u, v, hu, hv, hgap⟩ := center_gap hQ
    obtain ⟨p, q, hpq⟩ := hall u hu
    have hq : R q := hpq.2.2.1
    obtain ⟨x, z, hx, hz, hxz, hxp, hxq, hzp, hzq⟩ := four_two_avoid hP p q
    apply Classical.byContradiction
    intro hnone
    have hpair (a b c : Fin 10) (habc : Valid a b c) : (p, q) = (a, c) := by
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨p, u, q, a, b, c, hpq, habc, hne⟩
    have hright (y : Fin 10) (hy : Q y) : FarTwo y q := by
      obtain ⟨a, c, hac⟩ := hall y hy
      have heq : q = c := congrArg Prod.snd (hpair a y c hac)
      exact heq.symm ▸ hac.2.2.2.2.1
    have hnear (w y : Fin 10) (hw : P w) (hy : Q y) (hwp : w ≠ p) (hwq : w ≠ q) :
        ¬ FarTwo w y := fun h =>
      hwp (congrArg Prod.fst (hpair w y q ⟨hw, hy, hq, h, hright y hy, hwq⟩)).symm
    exact hxz (common_band_eq hgap (hnear x u hx hu hxp hxq) (hnear x v hx hv hxp hxq)
      (hnear z u hz hu hzp hzq) (hnear z v hz hv hzp hzq))
  · have hbad : ∃ y, Q y ∧ ¬ ∃ x z, Valid x y z := by
      apply Classical.byContradiction
      intro hnone
      apply hall
      intro y hy
      apply Classical.byContradiction
      intro h
      exact hnone ⟨y, hy, h⟩
    obtain ⟨y, hy, hyno⟩ := hbad
    obtain ⟨p, hp, hpy⟩ := four_far hP y
    obtain ⟨q, hq, hqy⟩ := four_far hR y
    have hpq : p = q := by
      apply Classical.byContradiction
      intro h
      exact hyno ⟨p, q, hp, hy, hq, hpy, far_flip hqy, h⟩
    subst q
    have hPl (a : Fin 10) (ha : P a) (hay : FarTwo a y) : a = p := by
      apply Classical.byContradiction
      intro h
      exact hyno ⟨a, p, ha, hy, hq, hay, far_flip hpy, h⟩
    have hRl (a : Fin 10) (ha : R a) (hay : FarTwo a y) : a = p := by
      apply Classical.byContradiction
      intro h
      exact hyno ⟨p, a, hp, hy, ha, hpy, far_flip hay, fun heq => h heq.symm⟩
    -- A failing center forces the same endpoint list on both sides.
    have hsubset (a : Fin 10) (ha : P a) : R a := center_saturation hR hRl (hPl a ha)
    obtain ⟨a, b, c, ha, hb, hc, hab, hcb, hac⟩ := two_far_some_center hP hQ
    exact ⟨a, b, c, c, b, a, ⟨ha, hb, hsubset c hc, hab, far_flip hcb, hac⟩,
      ⟨hc, hb, hsubset a ha, hcb, far_flip hab, hac.symm⟩,
      fun heq => hac (congrArg Prod.fst heq)⟩

/-- The list extension for the 2–3–2 reduction. -/
theorem palette_path_three {P Q R : Fin 10 → Prop}
    (hP : PaletteChoices 4 P) (hQ : PaletteChoices 3 Q) (hR : PaletteChoices 4 R) :
    ∃ x y z, P x ∧ Q y ∧ R z ∧ FarTwo x y ∧ FarTwo y z ∧ x ≠ z := by
  obtain ⟨x, y, z, _, _, _, h, _, _⟩ := palette_path_two_endpoint_pairs hP hQ hR
  exact ⟨x, y, z, h⟩

end Arena.P002Foundations
end Flattened_Arena_PalettePath

-- Source: Arena.PaletteInterval
section Flattened_Arena_PaletteInterval
                    

/-! A connected palette interval cannot cross a gap to remote exceptional
labels. This is the uniqueness step once the finite short-path certificate
has identified its surviving label interval. -/

namespace Arena.P002Foundations

theorem palette_interval_contained
    {l₁ r₁ l₂ r₂ : Nat} {q e c : Fin 10}
    (hq₁ : l₁ ≤ q.val ∧ q.val ≤ r₁) (hq₂ : l₂ ≤ q.val ∧ q.val ≤ r₂)
    (he : ∀ t : Fin 10, l₁ ≤ t.val → t.val ≤ r₁ → FarTwo e t)
    (hc : ∀ t : Fin 10, l₁ ≤ t.val → t.val ≤ r₁ → FarTwo c t)
    (hsub : ∀ x : Fin 10, l₂ ≤ x.val → x.val ≤ r₂ →
      (l₁ ≤ x.val ∧ x.val ≤ r₁) ∨ x = e ∨ x = c) :
    ∀ x : Fin 10, l₂ ≤ x.val → x.val ≤ r₂ → l₁ ≤ x.val ∧ x.val ≤ r₁ := by
  intro x hlx hrx
  have hq := q.isLt
  have hx := x.isLt
  constructor
  · apply Nat.le_of_not_gt
    intro hxl
    let z : Fin 10 := ⟨l₁ - 1, by omega⟩
    let lo : Fin 10 := ⟨l₁, by omega⟩
    have hzL : l₂ ≤ z.val := by change l₂ ≤ l₁ - 1; omega
    have hzR : z.val ≤ r₂ := by change l₁ - 1 ≤ r₂; omega
    have hloR : lo.val ≤ r₁ := by change l₁ ≤ r₁; omega
    rcases hsub z hzL hzR with h | h | h
    · have hn : l₁ ≤ l₁ - 1 := h.1
      omega
    · have hn : l₁ - 1 = e.val := congrArg Fin.val h
      have hf : e.val + 2 ≤ l₁ ∨ l₁ + 2 ≤ e.val := he lo (Nat.le_refl _) hloR
      omega
    · have hn : l₁ - 1 = c.val := congrArg Fin.val h
      have hf : c.val + 2 ≤ l₁ ∨ l₁ + 2 ≤ c.val := hc lo (Nat.le_refl _) hloR
      omega
  · apply Nat.le_of_not_gt
    intro hxr
    let z : Fin 10 := ⟨r₁ + 1, by omega⟩
    let hi : Fin 10 := ⟨r₁, by omega⟩
    have hzL : l₂ ≤ z.val := by change l₂ ≤ r₁ + 1; omega
    have hzR : z.val ≤ r₂ := by change r₁ + 1 ≤ r₂; omega
    have hhiL : l₁ ≤ hi.val := by change l₁ ≤ r₁; omega
    rcases hsub z hzL hzR with h | h | h
    · have hn : r₁ + 1 ≤ r₁ := h.2
      omega
    · have hn : r₁ + 1 = e.val := congrArg Fin.val h
      have hf : e.val + 2 ≤ r₁ ∨ r₁ + 2 ≤ e.val := he hi hhiL (Nat.le_refl _)
      omega
    · have hn : r₁ + 1 = c.val := congrArg Fin.val h
      have hf : c.val + 2 ≤ r₁ ∨ r₁ + 2 ≤ c.val := hc hi hhiL (Nat.le_refl _)
      omega

end Arena.P002Foundations
end Flattened_Arena_PaletteInterval

-- Source: Arena.SevenShortCertificate
section Flattened_Arena_SevenShortCertificate
                                
                            
                          
                              

/-!
# The seven-face short-path obstruction

Select three distinct residual labels on each side. A blocker on either side
of a legal pair must consist of its four forbidden labels, so the first legal
pair forces one block and the first pair that it misses forces the other.
The two possible orders give an exhaustive checker on increasing triples.

Kernel reduction verifies that a surviving candidate forbids all additional
residual labels and leaves a common interval separated from both endpoints.
The remainder transfers these properties to arbitrary palette predicates and
recovers the long endpoints from the same two fixed four-label selections.
-/

namespace Arena.P002Foundations

/-- Both rim-end middle lists can prevent every choice on the short path. The
witnesses may depend on the selected long endpoint pair. -/
def ShortBlocked (A B : Fin 10 → Prop) (e c : Fin 10) : Prop :=
  ∃ F G, PaletteChoices 4 F ∧ PaletteChoices 4 G ∧
    (∀ z, F z → FarTwo z e) ∧ (∀ w, G w → FarTwo w c) ∧
    ∀ x y, A x → B y → x ≠ e → y ≠ c → FarTwo x y →
      ((¬ ∃ z, F z ∧ FarTwo z x ∧ z ≠ y) ∨ (¬ ∃ w, G w ∧ FarTwo w y ∧ w ≠ x))

namespace SevenShort

private abbrev Color := Fin 10
private abbrev Pair := Color × Color

private def colors : List Color := List.finRange 10

private structure Triple where
  lo : Color
  mid : Color
  hi : Color

private def Triple.items (t : Triple) : List Color := [t.lo, t.mid, t.hi]

private def triplesAt (a : Color) : List Triple :=
  colors.flatMap fun b => if a.val < b.val then
    colors.filterMap fun c => if b.val < c.val then some ⟨a,b,c⟩ else none
    else []

private def triples : List Triple := colors.flatMap triplesAt

private def far (x y : Color) : Bool := decide (x.val + 2 ≤ y.val ∨ y.val + 2 ≤ x.val)

private theorem far_iff (x y : Color) : far x y = true ↔ FarTwo x y := by
  simp [far, FarTwo]

private def pred (x : Color) : Color := ⟨x.val - 1, by omega⟩
private def succ (x : Color) : Color := ⟨min (x.val + 1) 9, by omega⟩

/-- The neighborhood of the first entry, together with the second entry. At a
palette boundary an entry is duplicated. -/
private def ban (p : Pair) : List Color := [pred p.1, p.1, succ p.1, p.2]

private def viable (p : Pair) : Bool := (0 < p.1.val) && (p.1.val < 9)

private def hits (z : Color) (p : Pair) : Bool := !far z p.1 || z == p.2

private def covers (b p : Pair) : Bool := (ban b).all (fun z => hits z p)

private def legal (X Y : Triple) : List Pair :=
  X.items.flatMap fun x => Y.items.filterMap fun y => if far x y then some (x,y) else none

private abbrev Candidate := Option Pair × Option Pair

private def candidate (P : List Pair) : Candidate :=
  match P with
  | [] => (none, none)
  | a :: as => (some a, (as.find? fun p => !covers a p).map Prod.swap)

private def optCover (b : Option Pair) (p : Pair) : Bool :=
  match b with
  | none => false
  | some b => covers b p

private def optViable (b : Option Pair) : Bool :=
  match b with
  | none => true
  | some b => viable b

private def blocks (C : Candidate) (p : Pair) : Bool :=
  optCover C.1 p || optCover C.2 p.swap

private def full (P : List Pair) (C : Candidate) : Bool :=
  optViable C.1 && optViable C.2 && P.all (blocks C)

private def farFrom (e : Color) (b : Option Pair) : Bool :=
  match b with
  | none => true
  | some b => (ban b).all fun z => far z e

private def checkStructure (X Y : Triple) (C : Candidate) : Bool :=
  C.1.isSome && C.2.isSome &&
  -- Each extra short label yields an escape from these same blockers.
  (colors.all fun x => X.items.contains x ||
    Y.items.any fun y => far x y && !blocks C (x,y)) &&
  (colors.all fun y => Y.items.contains y ||
    X.items.any fun x => far x y && !blocks C (x,y)) &&
  -- The two residual triples have at least two shared colors.
  (X.items.any fun x => Y.items.contains x &&
    X.items.any fun y => x != y && Y.items.contains y) &&
  -- Their union is an interval.
  (colors.all fun z => (X.items.contains z || Y.items.contains z) ==
    (decide (min X.lo.val Y.lo.val ≤ z.val) && decide (z.val ≤ max X.hi.val Y.hi.val))) &&
  -- Both long endpoints are isolated from it on the integer palette path.
  (colors.all fun e => !(farFrom e C.1 || farFrom e C.2) ||
    (X.items ++ Y.items).all (fun z => far z e))

private def checkPair (X Y : Triple) : Bool :=
  let P := legal X Y
  let L := candidate P
  let R := (candidate (P.map Prod.swap)).swap
  !P.isEmpty && (!full P L || checkStructure X Y L) && (!full P R || checkStructure X Y R)

private def checkRow (a : Color) : Bool :=
  (triplesAt a).all fun X => triples.all fun Y => checkPair X Y

section KernelCheck

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem checkZero : checkRow 0 = true := by decide +kernel
private theorem checkOne : checkRow 1 = true := by decide +kernel
private theorem checkTwo : checkRow 2 = true := by decide +kernel
private theorem checkThree : checkRow 3 = true := by decide +kernel
private theorem checkFour : checkRow 4 = true := by decide +kernel
private theorem checkFive : checkRow 5 = true := by decide +kernel
private theorem checkSix : checkRow 6 = true := by decide +kernel
private theorem checkSeven : checkRow 7 = true := by decide +kernel
private theorem checkEight : checkRow 8 = true := by decide +kernel
private theorem checkNine : checkRow 9 = true := by decide +kernel

end KernelCheck

private theorem checkRow_all (a : Color) : checkRow a = true := by
  have h : ∀ a : Color, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by decide
  rcases h a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkZero
  · exact checkOne
  · exact checkTwo
  · exact checkThree
  · exact checkFour
  · exact checkFive
  · exact checkSix
  · exact checkSeven
  · exact checkEight
  · exact checkNine

private theorem hits_iff (z : Color) (p : Pair) :
    hits z p = true ↔ ¬ FarTwo z p.1 ∨ z = p.2 := by
  simp [hits, far, FarTwo, Bool.or_eq_true]

private theorem mem_ban (z : Color) (p : Pair) : z ∈ ban p ↔ hits z p = true := by
  rcases p with ⟨x,y⟩
  rw [hits_iff]
  simp only [ban, List.mem_cons, List.not_mem_nil, or_false, FarTwo]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · left; simp only [pred]; omega
    · left; omega
    · left; simp only [succ]; omega
    · exact Or.inr rfl
  · rintro (h | rfl)
    · by_cases h₁ : z.val < x.val
      · left; apply Fin.ext; simp only [pred]; omega
      · right
        by_cases h₂ : z.val = x.val
        · left; exact Fin.ext h₂
        · right; left; apply Fin.ext; simp only [succ]; omega
    · exact Or.inr (Or.inr (Or.inr rfl))

private def banAt (p : Pair) (i : Fin 4) : Color :=
  (ban p)[i.val]'(by simp [ban])

private theorem mem_banAt {p : Pair} {z : Color} : z ∈ ban p ↔ ∃ i, banAt p i = z := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    exact ⟨⟨i, by simpa [ban] using hi⟩, he⟩
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem (l := ban p) _

private theorem onto_four (m : Fin 4 → Fin 4) (hm : Function.Injective m) :
    ∀ j, ∃ i, m i = j := by
  intro j
  apply Classical.byContradiction
  intro hn
  have h (i : Fin 4) : m i ≠ j := fun h => hn ⟨i, h⟩
  exact no_injective_fin_succ 3 (fun i => eraseFin j (m i) (h i))
    (fun {_ _} hh => hm (eraseFin_injective j _ _ hh))

private def Fits (f : Fin 4 → Color) (p : Pair) : Prop := ∀ i, hits (f i) p = true

private def Exact (f : Fin 4 → Color) (o : Option Pair) : Prop :=
  match o with
  | none => True
  | some p => viable p = true ∧ ∀ z, z ∈ ban p ↔ ∃ i, f i = z

private theorem exact_of_fits {f : Fin 4 → Color} (hf : Function.Injective f) {p : Pair}
    (hfit : Fits f p) : Exact f (some p) := by
  classical
  have h (i) : ∃ j, banAt p j = f i := mem_banAt.mp ((mem_ban ..).mpr (hfit i))
  let m (i) := Classical.choose (h i)
  have hm (i) : banAt p (m i) = f i := Classical.choose_spec (h i)
  have hmi : Function.Injective m := by
    intro i j hij
    apply hf
    rw [← hm i, ← hm j, hij]
  have hms := onto_four m hmi
  have hi : Function.Injective (banAt p) := by
    intro i j hij
    obtain ⟨i', rfl⟩ := hms i
    obtain ⟨j', rfl⟩ := hms j
    exact congrArg m (hf ((hm i').symm.trans (hij.trans (hm j'))))
  constructor
  · have hleft : 0 < p.1.val := by
      apply Classical.byContradiction
      intro hn
      have hv : pred p.1 = p.1 := by apply Fin.ext; simp only [pred]; omega
      have he : banAt p 0 = banAt p 1 := hv
      exact (by decide : (0 : Fin 4) ≠ 1) (hi he)
    have hright : p.1.val < 9 := by
      apply Classical.byContradiction
      intro hn
      have hv : p.1 = succ p.1 := by apply Fin.ext; simp only [succ]; omega
      have he : banAt p 1 = banAt p 2 := hv
      exact (by decide : (1 : Fin 4) ≠ 2) (hi he)
    simp [viable, hleft, hright]
  · intro z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_banAt.mp hz
      obtain ⟨i, rfl⟩ := hms j
      exact ⟨i, (hm i).symm.trans hj⟩
    · rintro ⟨i, rfl⟩
      exact (mem_ban ..).mpr (hfit i)

private theorem covers_iff {f : Fin 4 → Color} {b : Pair} (h : Exact f (some b))
    (p : Pair) : covers b p = true ↔ Fits f p := by
  change viable b = true ∧ (∀ z, z ∈ ban b ↔ ∃ i, f i = z) at h
  rw [covers, List.all_eq_true]
  constructor
  · intro hh i
    exact hh (f i) ((h.2 _).mpr ⟨i, rfl⟩)
  · intro hh z hz
    obtain ⟨i, rfl⟩ := (h.2 z).mp hz
    exact hh i

private theorem optViable_of_exact {f : Fin 4 → Color} {b : Option Pair}
    (h : Exact f b) : optViable b = true := by
  cases b with
  | none => rfl
  | some p => exact h.1

private theorem full_of_exact {f g : Fin 4 → Color} {C : Candidate} {P : List Pair}
    (hl : Exact f C.1) (hr : Exact g C.2)
    (h : ∀ p ∈ P, blocks C p = true) : full P C = true := by
  simp [full, optViable_of_exact hl, optViable_of_exact hr, List.all_eq_true.mpr h]

private theorem candidate_complete {f g : Fin 4 → Color} (hf : Function.Injective f)
    (hg : Function.Injective g) {a : Pair} {as : List Pair}
    (hcover : ∀ p ∈ a :: as, Fits f p ∨ Fits g p.swap) (ha : Fits f a) :
    Exact f (candidate (a :: as)).1 ∧ Exact g (candidate (a :: as)).2 ∧
      full (a :: as) (candidate (a :: as)) = true := by
  have he := exact_of_fits hf ha
  have hself := (covers_iff he a).mpr ha
  cases hfind : as.find? (fun p => !covers a p) with
  | none =>
    rw [candidate, hfind]
    refine ⟨he, trivial, full_of_exact he (show Exact g none from trivial) ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [blocks, optCover, hself]
    · have h := List.find?_eq_none.mp hfind p hp
      simpa [blocks, optCover] using h
  | some b =>
    have hb : Fits g b.swap := by
      rcases hcover b (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)) with hl | hr
      · have hh := List.find?_some hfind
        simp [(covers_iff he b).mpr hl] at hh
      · exact hr
    have he' := exact_of_fits hg hb
    rw [candidate, hfind]
    refine ⟨he, he', full_of_exact he he' ?_⟩
    intro p hp
    rcases hcover p hp with hl | hr
    · simp [blocks, optCover, (covers_iff he p).mpr hl]
    · simp [blocks, optCover, (covers_iff he' p.swap).mpr hr]

private def Sorted (X : Triple) : Prop := X.lo.val < X.mid.val ∧ X.mid.val < X.hi.val

private theorem mem_triplesAt {X : Triple} (h : Sorted X) : X ∈ triplesAt X.lo := by
  obtain ⟨a,b,c⟩ := X
  obtain ⟨h₁,h₂⟩ := h
  unfold triplesAt
  refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
  rw [ite_eq_left h₁]
  exact List.mem_filterMap.mpr ⟨c, List.mem_finRange c, ite_eq_left h₂⟩

private theorem checkPair_of_sorted {X Y : Triple} (hX : Sorted X) (hY : Sorted Y) :
    checkPair X Y = true := by
  have h := List.all_eq_true.mp (checkRow_all X.lo) X (mem_triplesAt hX)
  exact List.all_eq_true.mp h Y (List.mem_flatMap.mpr ⟨Y.lo, List.mem_finRange _, mem_triplesAt hY⟩)

private theorem blocks_swap (C : Candidate) (p : Pair) : blocks C.swap p = blocks C p.swap := by
  cases C; cases p
  exact Bool.or_comm ..

private theorem certified_candidate {X Y : Triple} {f g : Fin 4 → Color}
    (hX : Sorted X) (hY : Sorted Y) (hf : Function.Injective f) (hg : Function.Injective g)
    (hcover : ∀ p ∈ legal X Y, Fits f p ∨ Fits g p.swap) :
    ∃ C, Exact f C.1 ∧ Exact g C.2 ∧ checkStructure X Y C = true := by
  have hcheck := checkPair_of_sorted hX hY
  unfold checkPair at hcheck
  simp only [Bool.and_eq_true, and_assoc] at hcheck
  obtain ⟨hne, hL, hR⟩ := hcheck
  cases hP : legal X Y with
  | nil => simp [hP] at hne
  | cons a as =>
    rw [hP] at hcover hL hR
    rcases hcover a (List.mem_cons_self ..) with h₁ | h₂
    · obtain ⟨h₃,h₄,h₅⟩ := candidate_complete hf hg hcover h₁
      exact ⟨_, h₃, h₄, by simpa [h₅] using hL⟩
    · have hs : ∀ p ∈ a.swap :: as.map Prod.swap, Fits g p ∨ Fits f p.swap := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (show p ∈ (a :: as).map Prod.swap from hp)
        simpa [or_comm] using hcover q hq
      obtain ⟨h₃,h₄,h₅⟩ := candidate_complete hg hf hs h₂
      let C := candidate ((a :: as).map Prod.swap)
      have hfull : full (a :: as) C.swap = true := full_of_exact h₄ h₃ (by
        intro p hp
        have hparts : ∀ q ∈ (a :: as).map Prod.swap, blocks C q = true := by
          have he : full ((a :: as).map Prod.swap) C = true := h₅
          simp only [full, Bool.and_eq_true, and_assoc, List.all_eq_true] at he
          exact he.2.2
        exact (blocks_swap C p).trans (hparts _ (List.mem_map_of_mem hp)))
      change (!full (a :: as) C.swap || checkStructure X Y C.swap) = true at hR
      exact ⟨C.swap, h₄, h₃, by simpa [hfull] using hR⟩

private theorem optCover_of_fits {f : Fin 4 → Color} {o : Option Pair}
    (h : Exact f o) (hs : o.isSome = true) {p : Pair} (hp : Fits f p) : optCover o p = true := by
  cases o with
  | none => cases hs
  | some b => exact (covers_iff h _).mpr hp

private theorem farFrom_of_exact {f : Fin 4 → Color} {o : Option Pair} (h : Exact f o)
    {e : Color} (he : ∀ i, FarTwo (f i) e) : farFrom e o = true := by
  cases o with
  | none => rfl
  | some b =>
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨i, rfl⟩ := (h.2 z).mp hz
    exact (far_iff ..).mpr (he i)

private theorem legal_mem {X Y : Triple} {x y : Color} :
    (x,y) ∈ legal X Y ↔ x ∈ X.items ∧ y ∈ Y.items ∧ FarTwo x y := by
  simp only [legal, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x', hx, y', hy, h⟩
    split at h
    · next hfar =>
        cases h
        exact ⟨hx, hy, (far_iff ..).mp hfar⟩
    · contradiction
  · rintro ⟨hx, hy, hfar⟩
    exact ⟨x, hx, y, hy, ite_eq_left ((far_iff ..).mpr hfar)⟩

private def Image (f : Fin 4 → Color) (z : Color) : Prop := ∃ i, f i = z

private theorem sorted_three {P : Color → Prop} {a b c : Color} (ha : P a) (hb : P b) (hc : P c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ X : Triple, Sorted X ∧ ∀ x ∈ X.items, P x := by
  have mk (l m r : Color) (hl : P l) (hm : P m) (hr : P r) (hlm : l.val < m.val)
      (hmr : m.val < r.val) : ∃ X : Triple, Sorted X ∧ ∀ x ∈ X.items, P x := by
    refine ⟨⟨l,m,r⟩, ⟨hlm,hmr⟩, ?_⟩
    intro x hx
    simp only [Triple.items, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hl
    · exact hm
    · exact hr
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  by_cases h₁ : a.val < b.val
  · by_cases h₂ : b.val < c.val
    · exact mk a b c ha hb hc h₁ h₂
    · by_cases h₃ : a.val < c.val
      · exact mk a c b ha hc hb h₃ (by omega)
      · exact mk c a b hc ha hb (by omega) h₁
  · by_cases h₂ : a.val < c.val
    · exact mk b a c hb ha hc (by omega) h₂
    · by_cases h₃ : b.val < c.val
      · exact mk b c a hb hc ha h₃ (by omega)
      · exact mk c b a hc hb ha (by omega) (by omega)

private theorem triple_from_image (f : Fin 4 → Color) (hf : Function.Injective f) (e : Color) :
    ∃ X : Triple, Sorted X ∧ ∀ x ∈ X.items, Image f x ∧ x ≠ e := by
  have mk (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (hi : f i ≠ e) (hj : f j ≠ e) (hk : f k ≠ e) :=
    sorted_three (P := fun x => Image f x ∧ x ≠ e)
      ⟨⟨i,rfl⟩,hi⟩ ⟨⟨j,rfl⟩,hj⟩ ⟨⟨k,rfl⟩,hk⟩
      (fun h => hij (hf h)) (fun h => hjk (hf h)) (fun h => hik (hf h))
  by_cases he : Image f e
  · obtain ⟨p,rfl⟩ := he
    have h : ∀ p : Fin 4, ∃ i j k : Fin 4,
        i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ≠ p ∧ j ≠ p ∧ k ≠ p := by decide
    obtain ⟨i,j,k,hij,hjk,hik,hi,hj,hk⟩ := h p
    exact mk i j k hij hjk hik (fun h => hi (hf h)) (fun h => hj (hf h)) (fun h => hk (hf h))
  · exact mk 0 1 2 (by decide) (by decide) (by decide)
      (fun h => he ⟨0,h⟩) (fun h => he ⟨1,h⟩) (fun h => he ⟨2,h⟩)

private theorem endpoint_mem_image {f : Fin 4 → Color} (hf : Function.Injective f)
    {X : Triple} {e : Color} (h : ∀ x, Image f x → x = e ∨ x ∈ X.items) : Image f e := by
  classical
  apply Classical.byContradiction
  intro hn
  let get (j : Fin 3) : Color := X.items[j.val]'(by simp [Triple.items])
  have hget (i : Fin 4) : ∃ j, get j = f i := by
    rcases h (f i) ⟨i,rfl⟩ with he | hm
    · exact False.elim (hn ⟨i,he⟩)
    · obtain ⟨j,hj,he⟩ := List.getElem_of_mem hm
      exact ⟨⟨j, by simpa [Triple.items] using hj⟩, he⟩
  exact no_injective_fin_succ 3 (fun i => Classical.choose (hget i)) (by
    intro i j hij
    apply hf
    exact (Classical.choose_spec (hget i)).symm.trans
      ((congrArg get hij).trans (Classical.choose_spec (hget j))))

private theorem fits_of_no_choice {F : Color → Prop} {f : Fin 4 → Color}
    (hf : ∀ i, F (f i)) {p : Pair} (h : ¬ ∃ z, F z ∧ FarTwo z p.1 ∧ z ≠ p.2) : Fits f p := by
  intro i
  apply (hits_iff ..).mpr
  by_cases hfar : FarTwo (f i) p.1
  · right
    by_cases he : f i = p.2
    · exact he
    · exact False.elim (h ⟨_, hf i, hfar, he⟩)
  · exact Or.inl hfar

private structure Region (A B : Color → Prop) (e c : Color) where
  support : Color → Prop
  lo : Nat
  hi : Nat
  span : ∀ z, support z ↔ lo ≤ z.val ∧ z.val ≤ hi
  within : ∀ z, support z → A z ∨ B z
  ae : A e
  bc : B c
  onlyA : ∀ z, A z → z = e ∨ support z
  onlyB : ∀ z, B z → z = c ∨ support z
  farE : ∀ z, support z → FarTwo z e
  farC : ∀ z, support z → FarTwo z c
  shared : ∃ q r, q ≠ r ∧ A q ∧ B q ∧ A r ∧ B r ∧ support q ∧ support r

private theorem region_of_blocked {A B : Color → Prop} {a b : Fin 4 → Color}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (haA : ∀ i, A (a i)) (hbB : ∀ i, B (b i)) {e c : Color} (h : ShortBlocked A B e c) :
    Nonempty (Region (Image a) (Image b) e c) := by
  obtain ⟨F,G,⟨f,hf,hfF⟩,⟨g,hg,hgG⟩,hF,hG,hblock⟩ := h
  obtain ⟨X,hX,hXX⟩ := triple_from_image a ha e
  obtain ⟨Y,hY,hYY⟩ := triple_from_image b hb c
  have hshort (x y) (hx : Image a x) (hy : Image b y) (he : x ≠ e) (hc : y ≠ c)
      (hfar : FarTwo x y) : Fits f (x,y) ∨ Fits g (y,x) := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact (hblock _ _ (haA i) (hbB j) he hc hfar).imp (fits_of_no_choice hfF) (fits_of_no_choice hgG)
  have hcover (p : Pair) (hp : p ∈ legal X Y) : Fits f p ∨ Fits g p.swap := by
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,hfar⟩ := legal_mem.mp hp
    exact hshort _ _ (hXX _ hx).1 (hYY _ hy).1 (hXX _ hx).2 (hYY _ hy).2 hfar
  obtain ⟨C,hL,hR,hcheck⟩ := certified_candidate hX hY hf hg hcover
  simp only [checkStructure, Bool.and_eq_true, and_assoc] at hcheck
  obtain ⟨hLs,hRs,hxExtra,hyExtra,hshared,hspan,hfar⟩ := hcheck
  have hCovered (x y) (h : Fits f (x,y) ∨ Fits g (y,x)) : blocks C (x,y) = true := by
    rcases h with h | h
    · simp [blocks, optCover_of_fits hL hLs h]
    · simp [blocks, optCover_of_fits hR hRs h]
  have hxOnly (x) (hx : Image a x) : x = e ∨ x ∈ X.items := by
    by_cases he : x = e
    · exact Or.inl he
    · right
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hxExtra x (List.mem_finRange x)) with hh | hh
      · exact List.contains_iff_mem.mp hh
      · obtain ⟨y,hy,hy'⟩ := List.any_eq_true.mp hh
        obtain ⟨hxy,hn⟩ := Bool.and_eq_true_iff.mp hy'
        have hv := hCovered x y (hshort _ _ hx (hYY _ hy).1 he (hYY _ hy).2 ((far_iff ..).mp hxy))
        simp [hv] at hn
  have hyOnly (y) (hy : Image b y) : y = c ∨ y ∈ Y.items := by
    by_cases hc : y = c
    · exact Or.inl hc
    · right
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hyExtra y (List.mem_finRange y)) with hh | hh
      · exact List.contains_iff_mem.mp hh
      · obtain ⟨x,hx,hx'⟩ := List.any_eq_true.mp hh
        obtain ⟨hxy,hn⟩ := Bool.and_eq_true_iff.mp hx'
        have hv := hCovered x y (hshort _ _ (hXX _ hx).1 hy (hXX _ hx).2 hc ((far_iff ..).mp hxy))
        simp [hv] at hn
  have hiso (u : Color) (hu : (farFrom u C.1 || farFrom u C.2) = true)
      (z : Color) (hz : z ∈ X.items ∨ z ∈ Y.items) : FarTwo z u := by
    have hh := List.all_eq_true.mp hfar u (List.mem_finRange u)
    simp only [hu, Bool.not_true, Bool.false_or] at hh
    exact (far_iff ..).mp (List.all_eq_true.mp hh z (List.mem_append.mpr hz))
  refine ⟨{
    support := fun z => z ∈ X.items ∨ z ∈ Y.items
    lo := min X.lo.val Y.lo.val
    hi := max X.hi.val Y.hi.val
    span := ?_
    within := fun z h => h.imp (fun hx => (hXX z hx).1) (fun hy => (hYY z hy).1)
    ae := endpoint_mem_image ha hxOnly
    bc := endpoint_mem_image hb hyOnly
    onlyA := fun z h => (hxOnly z h).imp_right Or.inl
    onlyB := fun z h => (hyOnly z h).imp_right Or.inr
    farE := hiso e (Bool.or_eq_true_iff.mpr (Or.inl (farFrom_of_exact hL fun i => hF _ (hfF i))))
    farC := hiso c (Bool.or_eq_true_iff.mpr (Or.inr (farFrom_of_exact hR fun i => hG _ (hgG i))))
    shared := ?_
  }⟩
  · intro z
    have hv := List.all_eq_true.mp hspan z (List.mem_finRange z)
    have hs := Bool.eq_iff_iff.mp (beq_iff_eq.mp hv)
    simpa only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] using hs
  · simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hshared
    obtain ⟨q,hqX,hqY,r,hrX,hne,hrY⟩ := hshared
    exact ⟨q,r,hne,(hXX _ hqX).1,(hYY _ hqY).1,(hXX _ hrX).1,(hYY _ hrY).1,
      Or.inl hqX, Or.inl hrX⟩

private theorem region_subset {A B : Color → Prop} {e₁ c₁ e₂ c₂ q : Color}
    (R₁ : Region A B e₁ c₁) (R₂ : Region A B e₂ c₂) (hq₁ : R₁.support q) (hq₂ : R₂.support q) :
    ∀ z, R₂.support z → R₁.support z := by
  have he (t : Color) (hl : R₁.lo ≤ t.val) (hr : t.val ≤ R₁.hi) : FarTwo e₁ t :=
    Or.symm (R₁.farE t ((R₁.span t).mpr ⟨hl,hr⟩))
  have hc (t : Color) (hl : R₁.lo ≤ t.val) (hr : t.val ≤ R₁.hi) : FarTwo c₁ t :=
    Or.symm (R₁.farC t ((R₁.span t).mpr ⟨hl,hr⟩))
  have hs (x : Color) (hl : R₂.lo ≤ x.val) (hr : x.val ≤ R₂.hi) :
      (R₁.lo ≤ x.val ∧ x.val ≤ R₁.hi) ∨ x = e₁ ∨ x = c₁ := by
    rcases R₂.within x ((R₂.span x).mpr ⟨hl,hr⟩) with hx | hx
    · rcases R₁.onlyA x hx with he | hT
      · exact Or.inr (Or.inl he)
      · exact Or.inl ((R₁.span x).mp hT)
    · rcases R₁.onlyB x hx with hc | hT
      · exact Or.inr (Or.inr hc)
      · exact Or.inl ((R₁.span x).mp hT)
  intro z hz
  obtain ⟨hl,hr⟩ := (R₂.span z).mp hz
  exact (R₁.span z).mpr (palette_interval_contained ((R₁.span q).mp hq₁)
    ((R₂.span q).mp hq₂) he hc hs z hl hr)

private theorem region_unique {A B : Color → Prop} {e₁ c₁ e₂ c₂ : Color}
    (R₁ : Region A B e₁ c₁) (R₂ : Region A B e₂ c₂) : e₁ = e₂ ∧ c₁ = c₂ := by
  -- At most one of the two shared labels can be the second missing A-color.
  -- This also covers equal long endpoint colors within a witness.
  obtain ⟨q,r,hne,hqA,_,hrA,_,hq₁,hr₁⟩ := R₁.shared
  have hinter : ∃ q, R₁.support q ∧ R₂.support q := by
    rcases R₂.onlyA q hqA with hqe | hq₂
    · rcases R₂.onlyA r hrA with hre | hr₂
      · exact False.elim (hne (hqe.trans hre.symm))
      · exact ⟨r,hr₁,hr₂⟩
    · exact ⟨q,hq₁,hq₂⟩
  obtain ⟨z,hz₁,hz₂⟩ := hinter
  have hsub := region_subset R₁ R₂ hz₁ hz₂
  constructor
  · rcases R₂.onlyA e₁ R₁.ae with he | ht
    · exact he
    · have h := R₁.farE e₁ (hsub e₁ ht)
      unfold FarTwo at h
      omega
  · rcases R₂.onlyB c₁ R₁.bc with hc | ht
    · exact hc
    · have h := R₁.farC c₁ (hsub c₁ ht)
      unfold FarTwo at h
      omega

end SevenShort

/-- At most one ordered pair of long endpoints can block extension through
the two short palettes; the two blocking witnesses need not agree. -/
theorem short_blocked_endpoint_unique {A B : Fin 10 → Prop} {e₁ c₁ e₂ c₂ : Fin 10}
    (hA : PaletteChoices 4 A) (hB : PaletteChoices 4 B)
    (h₁ : ShortBlocked A B e₁ c₁) (h₂ : ShortBlocked A B e₂ c₂) : e₁ = e₂ ∧ c₁ = c₂ := by
  obtain ⟨a,ha,haA⟩ := hA
  obtain ⟨b,hb,hbB⟩ := hB
  obtain ⟨R₁⟩ := SevenShort.region_of_blocked ha hb haA hbB h₁
  obtain ⟨R₂⟩ := SevenShort.region_of_blocked ha hb haA hbB h₂
  exact SevenShort.region_unique R₁ R₂

end Arena.P002Foundations
end Flattened_Arena_SevenShortCertificate

-- Source: Arena.SevenListExtension
section Flattened_Arena_SevenListExtension
                        
                                  

/-! The seven-cycle palette extension, with cyclic order `z-a-b-w-c-d-e`. -/

namespace Arena.P002Foundations

/-- Forbidding one color consumes at most one member of an injectively listed palette. -/
theorem paletteChoices_avoid_one {k : Nat} {P : Fin 10 → Prop} (p : Fin 10)
    (h : PaletteChoices (k + 1) P) : PaletteChoices k (fun x => P x ∧ x ≠ p) := by
  classical
  obtain ⟨labels, hinj, hP⟩ := h
  by_cases hh : ∃ i, labels i = p
  · obtain ⟨i, hi⟩ := hh
    let skip (j : Fin k) : Fin (k + 1) :=
      ⟨if j.val < i.val then j.val else j.val + 1, by
        have hj := j.isLt
        split <;> omega⟩
    have skip_ne (j : Fin k) : skip j ≠ i := by
      intro heq
      have hv := congrArg Fin.val heq
      by_cases hj : j.val < i.val <;> simp [skip, hj] at hv <;> omega
    have skip_inj : Function.Injective skip := by
      intro j l heq
      have hv := congrArg Fin.val heq
      apply Fin.ext
      by_cases hj : j.val < i.val <;> by_cases hl : l.val < i.val <;>
        simp [skip, hj, hl] at hv <;> omega
    exact ⟨fun j => labels (skip j), fun _ _ hEq => skip_inj (hinj hEq),
      fun j => ⟨hP _, fun hEq => skip_ne j (hinj (hEq.trans hi.symm))⟩⟩
  · let keep (j : Fin k) : Fin (k + 1) := ⟨j.val, by have h := j.isLt; omega⟩
    refine ⟨fun j => labels (keep j), ?_, fun j => ⟨hP _, fun heq => hh ⟨keep j, heq⟩⟩⟩
    intro j l heq
    exact Fin.ext (congrArg (fun i : Fin (k + 1) => i.val) (hinj heq))

/-- The closed neighborhood of `p` and the single color `d` consume at most
four members of an eight-color palette. -/
theorem paletteChoices_eight_far_ne_four {P : Fin 10 → Prop} (p d : Fin 10)
    (h : PaletteChoices 8 P) : PaletteChoices 4 (fun x => P x ∧ FarTwo x p ∧ x ≠ d) := by
  let left : Fin 10 := ⟨p.val - 1, by have hp := p.isLt; omega⟩
  let right : Fin 10 := ⟨min (p.val + 1) 9, by omega⟩
  obtain ⟨ls, hinj, hls⟩ := paletteChoices_avoid_one d
    (paletteChoices_avoid_one right (paletteChoices_avoid_one p (paletteChoices_avoid_one left h)))
  refine ⟨ls, hinj, fun i => ?_⟩
  obtain ⟨⟨⟨⟨hP, hleft⟩, hcenter⟩, hright⟩, hd⟩ := hls i
  refine ⟨hP, ?_, hd⟩
  have hl : (ls i).val ≠ p.val - 1 := fun heq => hleft (Fin.ext heq)
  have hp : (ls i).val ≠ p.val := fun heq => hcenter (Fin.ext heq)
  have hr : (ls i).val ≠ min (p.val + 1) 9 := fun heq => hright (Fin.ext heq)
  have hi := (ls i).isLt
  unfold FarTwo
  omega

private theorem seven_forall {Q : Fin 7 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2)
    (h3 : Q 3) (h4 : Q 4) (h5 : Q 5) (h6 : Q 6) : ∀ i, Q i := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    simp only [Fin.ext_iff]
    have hbound := i.isLt
    omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem far_symm {x y : Fin 10} (h : FarTwo x y) : FarTwo y x := h.symm

/-- The long path `e-d-c` and a compatible short pair `a-b` leave two
independent choices at the degree-two vertices `z,w`. -/
private theorem seven_join {P : Fin 7 → Fin 10 → Prop} {z a b w c d e : Fin 10}
    (hz : P 0 z) (ha : P 1 a) (hb : P 2 b) (hw : P 3 w)
    (hc : P 4 c) (hd : P 5 d) (he : P 6 e)
    (hza : FarTwo z a) (hab : FarTwo a b) (hwb : FarTwo w b) (hwc : FarTwo w c)
    (hed : FarTwo e d) (hdc : FarTwo d c) (hze : FarTwo z e)
    (hzb : z ≠ b) (hwa : w ≠ a) (hbc : b ≠ c) (hwd : w ≠ d)
    (hec : e ≠ c) (hzd : z ≠ d) (hae : a ≠ e) :
    ∃ col : Fin 7 → Fin 10, (∀ i, P i (col i)) ∧ SevenValid col := by
  let col (i : Fin 7) : Fin 10 := [z, a, b, w, c, d, e].get i
  refine ⟨col, ?_, ?_, ?_⟩
  · exact seven_forall (Q := fun i => P i (col i)) hz ha hb hw hc hd he
  · exact seven_forall (Q := fun i => FarTwo (col i) (col (i + 1)))
      hza hab (far_symm hwb) hwc (far_symm hdc) (far_symm hed) (far_symm hze)
  · exact seven_forall (Q := fun i => col i ≠ col (i + 2))
      hzb (Ne.symm hwa) hbc hwd (Ne.symm hec) (Ne.symm hzd) (Ne.symm hae)

private theorem short_blocked_of_no_seven_extension {P : Fin 7 → Fin 10 → Prop}
    (hz : PaletteChoices 8 (P 0)) (hw : PaletteChoices 8 (P 3)) {e d c : Fin 10}
    (he : P 6 e) (hd : P 5 d) (hc : P 4 c)
    (hed : FarTwo e d) (hdc : FarTwo d c) (hec : e ≠ c)
    (hno : ¬ ∃ col : Fin 7 → Fin 10, (∀ i, P i (col i)) ∧ SevenValid col) :
    ShortBlocked (P 1) (P 2) e c := by
  classical
  let F : Fin 10 → Prop := fun z => P 0 z ∧ FarTwo z e ∧ z ≠ d
  let G : Fin 10 → Prop := fun w => P 3 w ∧ FarTwo w c ∧ w ≠ d
  refine ⟨F, G, paletteChoices_eight_far_ne_four e d hz,
    paletteChoices_eight_far_ne_four c d hw, fun _ h => h.2.1, fun _ h => h.2.1, ?_⟩
  intro a b ha hb hae hbc hab
  by_cases hza : ∃ z, F z ∧ FarTwo z a ∧ z ≠ b
  · right
    rintro ⟨w, ⟨hw', hwc, hwd⟩, hwb, hwa⟩
    obtain ⟨z, ⟨hz', hze, hzd⟩, hza, hzb⟩ := hza
    exact hno (seven_join hz' ha hb hw' hc hd he hza hab hwb hwc hed hdc hze
      hzb hwa hbc hwd hec hzd hae)
  · exact Or.inl hza

/-- Arbitrary lists with the seven-face lower bounds admit a cyclic labeling.
The long path supplies two distinct endpoint pairs, but at most one can be
blocked by the remaining short route. -/
theorem palette_seven_cycle {P : Fin 7 → Fin 10 → Prop}
    (hz : PaletteChoices 8 (P 0)) (ha : PaletteChoices 4 (P 1))
    (hb : PaletteChoices 4 (P 2)) (hw : PaletteChoices 8 (P 3))
    (hc : PaletteChoices 4 (P 4)) (hd : PaletteChoices 3 (P 5))
    (he : PaletteChoices 4 (P 6)) :
    ∃ col : Fin 7 → Fin 10, (∀ i, P i (col i)) ∧ SevenValid col := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨e₁, d₁, c₁, e₂, d₂, c₂, ⟨he₁, hd₁, hc₁, hed₁, hdc₁, hec₁⟩,
    ⟨he₂, hd₂, hc₂, hed₂, hdc₂, hec₂⟩, hpairs⟩ := palette_path_two_endpoint_pairs he hd hc
  have h₁ := short_blocked_of_no_seven_extension hz hw he₁ hd₁ hc₁ hed₁ hdc₁ hec₁ hno
  have h₂ := short_blocked_of_no_seven_extension hz hw he₂ hd₂ hc₂ hed₂ hdc₂ hec₂ hno
  obtain ⟨heq, hcq⟩ := short_blocked_endpoint_unique ha hb h₁ h₂
  exact hpairs (Prod.ext heq hcq)

end Arena.P002Foundations
end Flattened_Arena_SevenListExtension

-- Source: Arena.SevenConfiguration
section Flattened_Arena_SevenConfiguration
                       
                           
                               

/-! The external lists and gluing for a 7-cycle with degree-two vertices at 0 and 3. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- The finite palette theorem needed by the seven-cycle reduction. -/
def SevenListExtensionStatement : Prop :=
  ∀ P : Fin 7 → Fin 10 → Prop,
    PaletteChoices 8 (P 0) → PaletteChoices 4 (P 1) → PaletteChoices 4 (P 2) →
    PaletteChoices 8 (P 3) → PaletteChoices 4 (P 4) → PaletteChoices 3 (P 5) →
    PaletteChoices 4 (P 6) →
    ∃ c : Fin 7 → Fin 10, (∀ i, P i (c i)) ∧ SevenValid c

private theorem prev_next : ∀ i : Fin 7, (i + 6) + 1 = i := by decide
private theorem next_prev : ∀ i : Fin 7, (i + 1) + 6 = i := by decide
private theorem next_ne_prev : ∀ i : Fin 7, i + 1 ≠ i + 6 := by decide
private theorem prev_two : ∀ i : Fin 7, (i + 6) + 2 = i + 1 := by decide

private theorem degree_two_cover {n : Nat} {A : Vertex n → Vertex n → Prop}
    {u a b : Vertex n} (hd : DegreeTwoAt A u) (hab : a ≠ b) (ha : A u a) (hb : A u b) :
    ∀ x, A u x → x = a ∨ x = b := by
  obtain ⟨p, q, _, _, _, h⟩ := hd
  intro x hx
  rcases h a ha with ha' | ha' <;> rcases h b hb with hb' | hb'
  · exact (hab (ha'.trans hb'.symm)).elim
  · exact (h x hx).imp (fun e => e.trans ha'.symm) (fun e => e.trans hb'.symm)
  · exact (h x hx).elim (fun e => Or.inr (e.trans hb'.symm))
      (fun e => Or.inl (e.trans ha'.symm))
  · exact (hab (ha'.trans hb'.symm)).elim

/-- With one specified neighbor, at most two other vertices are needed to cover the rest. -/
private theorem other_neighbors_cover {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsub : Subcubic n A) {u x : Vertex n} (hux : A u x) :
    ∃ p : Vertex n × Vertex n, ∀ z, A u z → z ≠ x → z = p.1 ∨ z = p.2 := by
  classical
  by_cases ha : ∃ a, A u a ∧ a ≠ x
  · obtain ⟨a, hua, hax⟩ := ha
    by_cases hb : ∃ b, A u b ∧ b ≠ x ∧ b ≠ a
    · obtain ⟨b, hub, hbx, hba⟩ := hb
      refine ⟨(a, b), ?_⟩
      intro z huz hzx
      by_cases hza : z = a
      · exact Or.inl hza
      · refine Or.inr (Classical.byContradiction fun hzb => ?_)
        exact hsub u ⟨x, a, b, z, hax.symm, hbx.symm, hzx.symm, hba.symm,
          (fun h => hza h.symm), (fun h => hzb h.symm), hux, hua, hub, huz⟩
    · exact ⟨(a, a), fun z huz hzx =>
        Or.inl (Classical.byContradiction fun hza => hb ⟨z, huz, hzx, hza⟩)⟩
  · exact ⟨(x, x), fun z huz hzx => (ha ⟨z, huz, hzx⟩).elim⟩

private def sevenListSize (i : Fin 7) : Nat :=
  if i = 0 ∨ i = 3 then 8 else if i = 5 then 3 else 4

private theorem seven_budget : ∀ i : Fin 7,
    sevenListSize i + 3 * (if i = 0 ∨ i = 3 then 0 else 1) +
      ((if i = 0 ∨ i = 3 then 0 else 2) +
       (if i + 1 = 0 ∨ i + 1 = 3 then 0 else 1) +
       (if i + 6 = 0 ∨ i + 6 = 3 then 0 else 1)) ≤ 10 := by decide

/-- Delete the cycle, construct its exact external lists, and glue a valid cycle labeling
back into the graph. The graph-theoretic cycle restrictions are explicit in this version. -/
theorem seven_configuration_of_cycle_geometry {n : Nat} {A : Vertex n → Vertex n → Prop}
    (extension : SevenListExtensionStatement) (hA : Adj n A) (hsub : Subcubic n A)
    (hdel : AllProperDeletionsLabelable A) (v : Fin 7 → Vertex n)
    (hv : Function.Injective v) (hedge : ∀ i, A (v i) (v (i + 1)))
    (hz : DegreeTwoAt A (v 0)) (hw : DegreeTwoAt A (v 3))
    (hchord : ∀ i j, A (v i) (v j) → j = i + 1 ∨ i = j + 1)
    (hshared : ∀ i j w, i ≠ j → (∀ k, w ≠ v k) → A (v i) w → A (v j) w → False) :
    L21Labeling n A := by
  classical
  let S : Vertex n → Prop := fun x => ∃ i, v i = x
  have hmem (i : Fin 7) : S (v i) := ⟨i, rfl⟩
  obtain ⟨old, hout⟩ := hdel S ⟨v 0, hmem 0⟩
  have hprev (i : Fin 7) : A (v i) (v (i + 6)) := by
    have h := hedge (i + 6)
    rw [prev_next] at h
    exact hA.1 _ _ h
  have hneigh (i : Fin 7) : v (i + 1) ≠ v (i + 6) := fun h => next_ne_prev i (hv h)
  have hone : ∀ s x y, S s → ¬ S x → ¬ S y → A s x → A s y → x = y := by
    rintro _ x y ⟨i, rfl⟩ hx hy hix hiy
    refine Classical.byContradiction fun hxy => ?_
    exact hsub (v i) ⟨v (i + 1), v (i + 6), x, y, hneigh i,
      (fun h => hx ⟨i + 1, h⟩), (fun h => hy ⟨i + 1, h⟩),
      (fun h => hx ⟨i + 6, h⟩), (fun h => hy ⟨i + 6, h⟩), hxy,
      hedge i, hprev i, hix, hiy⟩
  have hactive (i : Fin 7) (x : Vertex n) (hx : ¬ S x) (hix : A (v i) x) :
      ¬ (i = 0 ∨ i = 3) := by
    intro hd
    have hd' : DegreeTwoAt A (v i) := by
      rcases hd with rfl | rfl
      · exact hz
      · exact hw
    rcases degree_two_cover hd' (hneigh i) (hedge i) (hprev i) x hix with h | h
    · exact hx ⟨i + 1, h.symm⟩
    · exact hx ⟨i + 6, h.symm⟩
  have houtside (i : Fin 7) : ∃ t, ∀ w, ¬ S w → A (v i) w → w = t := by
    by_cases hex : ∃ w, ¬ S w ∧ A (v i) w
    · obtain ⟨w, hw', hiw⟩ := hex
      exact ⟨w, fun x hx hix => hone (v i) x w (hmem i) hx hw' hix hiw⟩
    · exact ⟨v i, fun x hx hix => (hex ⟨x, hx, hix⟩).elim⟩
  let ext (i : Fin 7) := Classical.choose (houtside i)
  have hext (i : Fin 7) (w : Vertex n) : ¬ S w → A (v i) w → w = ext i :=
    Classical.choose_spec (houtside i) w
  have harms (i : Fin 7) : ∃ p : Vertex n × Vertex n,
      A (v i) (ext i) → ∀ x, A (ext i) x → x ≠ v i → x = p.1 ∨ x = p.2 := by
    by_cases h : A (v i) (ext i)
    · obtain ⟨p, hp⟩ := other_neighbors_cover hsub (hA.1 _ _ h)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(v i, v i), fun h' => (h h').elim⟩
  let arms (i : Fin 7) := Classical.choose (harms i)
  have harms_spec (i : Fin 7) := Classical.choose_spec (harms i)
  let near (i : Fin 7) : List (Fin 10) := if i = 0 ∨ i = 3 then [] else [old (ext i)]
  let throughOutside (i : Fin 7) : List (Fin 10) :=
    if i = 0 ∨ i = 3 then [] else [old (arms i).1, old (arms i).2]
  let two (i : Fin 7) : List (Fin 10) := throughOutside i ++ near (i + 1) ++ near (i + 6)
  have hnear (i : Fin 7) (x : Vertex n) (hx : ¬ S x) (hix : A (v i) x) : old x ∈ near i := by
    simp [near, hactive i x hx hix, hext i x hx hix]
  have hcycleNeighbors (i j : Fin 7) (h : A (v i) (v j)) : j = i + 1 ∨ j = i + 6 := by
    rcases hchord i j h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by rw [h', next_prev])
  have htwo (i : Fin 7) (w x : Vertex n) (hx : ¬ S x)
      (hiw : A (v i) w) (hwx : A w x) (hne : v i ≠ x) : old x ∈ two i := by
    by_cases hws : S w
    · obtain ⟨j, rfl⟩ := hws
      rcases hcycleNeighbors i j hiw with rfl | rfl
      · simp only [two, List.mem_append]
        exact Or.inl (Or.inr (hnear (i + 1) x hx hwx))
      · simp only [two, List.mem_append]
        exact Or.inr (hnear (i + 6) x hx hwx)
    · have ha := hactive i w hws hiw
      have he := hext i w hws hiw
      have hc := harms_spec i (he ▸ hiw) x (he ▸ hwx) hne.symm
      have hc' : old x = old (arms i).1 ∨ old x = old (arms i).2 :=
        hc.imp (congrArg old) (congrArg old)
      simp only [two, List.mem_append]
      exact Or.inl (Or.inl (by simpa [throughOutside, ha] using hc'))
  have hnear_len (i : Fin 7) : (near i).length = (if i = 0 ∨ i = 3 then 0 else 1) := by
    by_cases h : i = 0 ∨ i = 3 <;> simp [near, h]
  have hthrough_len (i : Fin 7) : (throughOutside i).length = (if i = 0 ∨ i = 3 then 0 else 2) := by
    by_cases h : i = 0 ∨ i = 3 <;> simp [throughOutside, h]
  let P (i : Fin 7) := ExternalOK A S old (v i)
  have hchoices (i : Fin 7) : PaletteChoices (sevenListSize i) (P i) := by
    apply external_choices_of_cover (near i) (two i) (hnear i) (htwo i)
    simpa only [two, List.length_append, hnear_len, hthrough_len] using seven_budget i
  obtain ⟨c, hc, hvalid⟩ := extension P (hchoices 0) (hchoices 1) (hchoices 2)
    (hchoices 3) (hchoices 4) (hchoices 5) (hchoices 6)
  let inside (u : Vertex n) : Fin 10 := if hs : S u then c (Classical.choose hs) else old u
  have hinside (i : Fin 7) : inside (v i) = c i := by
    unfold inside
    rw [dite_eq_left (hmem i)]
    exact congrArg c (hv (Classical.choose_spec (hmem i)))
  apply extend_from_external_lists hA old inside hout hone
  · rintro _ ⟨i, rfl⟩
    rw [hinside]
    exact hc i
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij
    rw [hinside, hinside]
    rcases hchord i j hij with h | h
    · rw [h]
      exact hvalid.1 i
    · rw [h]
      exact farTwo_symm (hvalid.1 j)
  · rintro _ w _ ⟨i, rfl⟩ ⟨j, rfl⟩ hiw hwj hij
    rw [hinside, hinside]
    by_cases hws : S w
    · obtain ⟨k, rfl⟩ := hws
      rcases hcycleNeighbors k i (hA.1 _ _ hiw) with hi | hi <;>
        rcases hcycleNeighbors k j hwj with hj | hj
      · exact (hij (congrArg v (hi.trans hj.symm))).elim
      · have h := hvalid.2 (k + 6)
        rw [prev_two] at h
        rw [hi, hj]
        exact h.symm
      · have h := hvalid.2 (k + 6)
        rw [prev_two] at h
        rw [hi, hj]
        exact h
      · exact (hij (congrArg v (hi.trans hj.symm))).elim
    · exact (hshared i j w (fun h => hij (congrArg v h)) (fun k h => hws ⟨k, h.symm⟩)
        hiw (hA.1 _ _ hwj)).elim

/-- A seven-cycle with degree-two vertices three steps apart is reducible whenever
the seven-list extension property holds. -/
theorem seven_configuration_with_palette {n : Nat} {A : Vertex n → Vertex n → Prop}
    (extension : SevenListExtensionStatement) (hA : Adj n A) (hsub : Subcubic n A)
    (hshort : NoShortCycles n A) (hdel : AllProperDeletionsLabelable A)
    (v : Fin 7 → Vertex n) (hv : Function.Injective v)
    (hedge : ∀ i, A (v i) (v (i + 1))) (hz : DegreeTwoAt A (v 0))
    (hw : DegreeTwoAt A (v 3)) : L21Labeling n A :=
  seven_configuration_of_cycle_geometry extension hA hsub hdel v hv hedge hz hw
    (seven_chordless hA hshort v hv hedge) (seven_no_shared_outside hA hshort v hv hedge)

/-- A seven-cycle with two degree-two vertices three steps apart is reducible. -/
theorem seven_configuration {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hA : Adj n A) (hsub : Subcubic n A) (hshort : NoShortCycles n A)
    (hdel : AllProperDeletionsLabelable A) (v : Fin 7 → Vertex n) (hv : Function.Injective v)
    (hedge : ∀ i, A (v i) (v (i + 1))) (hz : DegreeTwoAt A (v 0))
    (hw : DegreeTwoAt A (v 3)) : L21Labeling n A :=
  seven_configuration_with_palette (fun P => palette_seven_cycle (P := P))
    hA hsub hshort hdel v hv hedge hz hw

end Arena.P002Foundations
end Flattened_Arena_SevenConfiguration

-- Source: Arena.LeafDeletion
section Flattened_Arena_LeafDeletion
                          

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

theorem L21Far_symm {x y : Fin 10} (h : L21Far x y) : L21Far y x := by
  unfold L21Far at *
  have hneg : Int.ofNat y.val - Int.ofNat x.val =
      -(Int.ofNat x.val - Int.ofNat y.val) := by omega
  rw [hneg, Int.natAbs_neg]
  exact h

/-- L(2,1)-valid labeling away from one distinguished vertex. Edge paths with
endpoints away from the vertex are included, even if their middle point is it. -/
def L21Away (n : Nat) (A : Vertex n → Vertex n → Prop)
    (leaf : Vertex n) : Prop :=
  ∃ label : Vertex n → Fin 10,
    (∀ u v, u ≠ leaf → v ≠ leaf → A u v → L21Far (label u) (label v)) ∧
    (∀ u w v, u ≠ leaf → v ≠ leaf →
      A u w → A w v → u ≠ v → label u ≠ label v)

theorem parent_no_three_other_neighbors
    (hadj : Adj n A) (hsub : Subcubic n A)
    (leaf parent : Vertex n) (hparent : A parent leaf)
    {a b c : Vertex n}
    (hpa : A parent a) (hpb : A parent b) (hpc : A parent c)
    (haLeaf : a ≠ leaf) (hbLeaf : b ≠ leaf) (hcLeaf : c ≠ leaf)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hla : leaf ≠ a := haLeaf.symm
  have hlb : leaf ≠ b := hbLeaf.symm
  have hlc : leaf ≠ c := hcLeaf.symm
  exact hsub parent ⟨leaf, a, b, c, hla, hlb, hlc, hab, hac, hbc,
    hparent, hpa, hpb, hpc⟩

theorem two_neighbor_label_cover
    (hadj : Adj n A) (hsub : Subcubic n A)
    (leaf parent : Vertex n) (hparent : A parent leaf)
    (label : Vertex n → Fin 10) :
    ∃ b c : Fin 10, ∀ v, A parent v → v ≠ leaf →
      label v = b ∨ label v = c := by
  classical
  have hno3 : ∀ a b c, A parent a → A parent b → A parent c →
      a ≠ leaf → b ≠ leaf → c ≠ leaf →
      a ≠ b → a ≠ c → b ≠ c → False := by
    intro a b c hpa hpb hpc ha hb hc hab hac hbc
    exact parent_no_three_other_neighbors hadj hsub leaf parent hparent
      hpa hpb hpc ha hb hc hab hac hbc
  by_cases hfirst : ∃ v, A parent v ∧ v ≠ leaf
  · obtain ⟨v₁, hv₁, hv₁Leaf⟩ := hfirst
    by_cases hsecond : ∃ v, A parent v ∧ v ≠ leaf ∧ v ≠ v₁
    · obtain ⟨v₂, hv₂, hv₂Leaf, hv₂ne⟩ := hsecond
      refine ⟨label v₁, label v₂, ?_⟩
      intro v hpv hvLeaf
      by_cases hv₁Eq : v = v₁
      · left
        simpa [hv₁Eq]
      · by_cases hv₂Eq : v = v₂
        · right
          simpa [hv₂Eq]
        · have hv₁v : v₁ ≠ v := fun hEq => hv₁Eq hEq.symm
          have hv₂v : v₂ ≠ v := fun hEq => hv₂Eq hEq.symm
          exact False.elim (hno3 v₁ v₂ v hv₁ hv₂ hpv hv₁Leaf hv₂Leaf
            hvLeaf hv₂ne.symm hv₁v hv₂v)
    · refine ⟨label v₁, label v₁, ?_⟩
      intro v hpv hvLeaf
      by_cases heq : v = v₁
      · left
        simpa [heq]
      · have : False := hsecond ⟨v, hpv, hvLeaf, heq⟩
        exact False.elim this
  · refine ⟨label parent, label parent, ?_⟩
    intro v hpv hvLeaf
    exact False.elim (hfirst ⟨v, hpv, hvLeaf⟩)

/-- Extend an L(2,1)-labeling across a degree-one vertex when the parent has at
most two other neighbors, as follows from subcubicity. -/
theorem extend_leaf_labeling
    (hadj : Adj n A) (hsub : Subcubic n A)
    (hsym : ∀ u v, A u v → A v u)
    (leaf parent : Vertex n)
    (hparent : A parent leaf)
    (hleaf : ∀ v, A leaf v → v = parent)
    (hbase : L21Away n A leaf) :
    ∃ fullLabel : Vertex n → Fin 10,
      (∀ u v, A u v → L21Far (fullLabel u) (fullLabel v)) ∧
      (∀ u w v, A u w → A w v → u ≠ v → fullLabel u ≠ fullLabel v) := by
  obtain ⟨label, hedgeAway, hpathAway⟩ := hbase
  have hparentNe : parent ≠ leaf := by
    intro h
    subst leaf
    exact hadj.2 parent hparent
  obtain ⟨b, c, hcover⟩ :=
    two_neighbor_label_cover hadj hsub leaf parent hparent label
  obtain ⟨x, hxFar, hxB, hxC⟩ := leaf_label_extension (label parent) b c
  let fullLabel : Vertex n → Fin 10 := fun v => if v = leaf then x else label v
  refine ⟨fullLabel, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u = leaf
    · subst u
      have hvParent : v = parent := hleaf v huv
      subst v
      have hleafLabel : fullLabel leaf = x := by simp [fullLabel]
      have hparentLabel : fullLabel parent = label parent := by
        simp [fullLabel, hparentNe]
      rw [hleafLabel, hparentLabel]
      exact hxFar
    · by_cases hv : v = leaf
      · subst v
        have huParent : u = parent := by
          apply hleaf u
          exact hsym u leaf huv
        subst u
        have hfar := L21Far_symm hxFar
        have hleafLabel : fullLabel leaf = x := by simp [fullLabel]
        have hparentLabel : fullLabel parent = label parent := by
          simp [fullLabel, hparentNe]
        rw [hparentLabel, hleafLabel]
        exact hfar
      · simpa [fullLabel, hu, hv] using hedgeAway u v hu hv huv
  · intro u w v huw hwv huvNe
    by_cases hu : u = leaf
    · subst u
      have hwParent : w = parent := hleaf w huw
      subst w
      have hvNotLeaf : v ≠ leaf := by
        intro hv
        subst v
        exact huvNe rfl
      have hlabels := hcover v hwv hvNotLeaf
      have hne : x ≠ label v := by
        rcases hlabels with hbv | hcv
        · intro heq
          exact hxB (heq.trans hbv)
        · intro heq
          exact hxC (heq.trans hcv)
      simpa [fullLabel, hvNotLeaf] using hne
    · by_cases hv : v = leaf
      · subst v
        have hwParent : w = parent := hleaf w (hsym w leaf hwv)
        subst w
        have huParent : A parent u := hsym u parent huw
        have huNotLeaf : u ≠ leaf := hu
        have hlabels := hcover u huParent huNotLeaf
        have hne : label u ≠ x := by
          rcases hlabels with hbu | hcu
          · intro heq
            have hxb : x = b := heq.symm.trans hbu
            exact hxB hxb
          · intro heq
            have hxc : x = c := heq.symm.trans hcu
            exact hxC hxc
        simpa [fullLabel, hu] using hne
      · simpa [fullLabel, hu, hv] using hpathAway u w v hu hv huw hwv huvNe

end Arena.P002Foundations
end Flattened_Arena_LeafDeletion

-- Source: Arena.SmallConfigurations
section Flattened_Arena_SmallConfigurations
                       
                         
                        
                                   

/-! The adjacent degree-two and degree-two-ended path reductions. -/

namespace Arena.P002Foundations

open Arena.Spec

variable {n : Nat} {A : Vertex n → Vertex n → Prop}

/-- After naming one neighbor of a degree-two vertex, one more vertex covers
all the other neighbors. -/
private theorem two_neighbors_from {u m : Vertex n}
    (hdeg : DegreeTwoAt A u) (hum : A u m) :
    ∃ p, ∀ r, A u r → r = m ∨ r = p := by
  obtain ⟨a, b, _, _, _, hcov⟩ := hdeg
  rcases hcov m hum with hma | hmb
  · subst m
    exact ⟨b, hcov⟩
  · subst m
    exact ⟨a, fun r hr => (hcov r hr).elim Or.inr Or.inl⟩

/-- At most one additional neighbor remains when two different neighbors of
a subcubic vertex are already named. -/
private theorem three_neighbors_from (hsub : Subcubic n A)
    {m u v : Vertex n} (huv : u ≠ v) (hmu : A m u) (hmv : A m v) :
    ∃ p, ∀ r, A m r → r = u ∨ r = v ∨ r = p := by
  classical
  by_cases hthird : ∃ p, A m p ∧ p ≠ u ∧ p ≠ v
  · obtain ⟨p, hmp, hpu, hpv⟩ := hthird
    refine ⟨p, ?_⟩
    intro r hmr
    by_cases hru : r = u
    · exact Or.inl hru
    by_cases hrv : r = v
    · exact Or.inr (Or.inl hrv)
    by_cases hrp : r = p
    · exact Or.inr (Or.inr hrp)
    exact False.elim (hsub m ⟨u, v, p, r, huv, hpu.symm, Ne.symm hru,
      hpv.symm, Ne.symm hrv, Ne.symm hrp, hmu, hmv, hmp, hmr⟩)
  · refine ⟨m, ?_⟩
    intro r hmr
    by_cases hru : r = u
    · exact Or.inl hru
    by_cases hrv : r = v
    · exact Or.inr (Or.inl hrv)
    exact False.elim (hthird ⟨r, hmr, hru, hrv⟩)

private theorem outside_eq_of_one_inside {S : Vertex n → Prop}
    {s m p : Vertex n} (hm : S m)
    (hcov : ∀ r, A s r → r = m ∨ r = p) :
    ∀ r, ¬ S r → A s r → r = p := by
  intro r hr hsr
  apply (hcov r hsr).resolve_left
  intro heq
  subst r
  exact hr hm

private theorem outside_eq_of_two_inside {S : Vertex n → Prop}
    {s u v p : Vertex n} (hu : S u) (hv : S v)
    (hcov : ∀ r, A s r → r = u ∨ r = v ∨ r = p) :
    ∀ r, ¬ S r → A s r → r = p := by
  intro r hr hsr
  rcases hcov r hsr with rfl | rfl | heq
  · exact False.elim (hr hu)
  · exact False.elim (hr hv)
  · exact heq

/-- Paths through the extra neighbor contribute at most two labels. The extra
neighbor may be a dummy if there is no such edge. -/
private theorem through_extra_label_cover (hadj : Adj n A) (hsub : Subcubic n A)
    (s p : Vertex n) (old : Vertex n → Fin 10) :
    ∃ b c : Fin 10, ∀ r, A s p → A p r → s ≠ r → old r = b ∨ old r = c := by
  classical
  by_cases hps : A p s
  · obtain ⟨b, c, hcov⟩ := two_neighbor_label_cover hadj hsub s p hps old
    exact ⟨b, c, fun r _ hpr hsr => hcov r hpr hsr.symm⟩
  · refine ⟨old s, old s, ?_⟩
    intro _ hst _ _
    exact False.elim (hps (hadj.1 s p hst))

private theorem farTwo_distinct {a b : Fin 10} (h : FarTwo a b) : a ≠ b := by
  intro heq
  subst b
  rcases h with h | h <;> omega

private theorem endpoint_choices (hadj : Adj n A) (hsub : Subcubic n A)
    {S : Vertex n → Prop} {s m p q : Vertex n} (old : Vertex n → Fin 10)
    (hcov : ∀ t, A s t → t = m ∨ t = p)
    (hp : ∀ r, ¬ S r → A s r → r = p)
    (hq : ∀ r, ¬ S r → A m r → r = q) :
    PaletteChoices 4 (ExternalOK A S old s) := by
  obtain ⟨b, c, hextra⟩ := through_extra_label_cover hadj hsub s p old
  refine external_choices_of_cover [old p] [b, c, old q] ?_ ?_ (by
    change 4 + 3 * 1 + 3 ≤ 10
    decide)
  · intro r hr hsr
    simp [hp r hr hsr]
  · intro t r hr hst htr hsr
    rcases hcov t hst with rfl | rfl
    · simp [hq r hr htr]
    · rcases hextra r hst htr hsr with hb | hc
      · simp [hb]
      · simp [hc]

private theorem center_choices (hadj : Adj n A) (hsub : Subcubic n A)
    {S : Vertex n → Prop} {s u v p q r : Vertex n} (old : Vertex n → Fin 10)
    (hcov : ∀ t, A s t → t = u ∨ t = v ∨ t = p)
    (hp : ∀ j, ¬ S j → A s j → j = p)
    (hq : ∀ j, ¬ S j → A u j → j = q)
    (hr : ∀ j, ¬ S j → A v j → j = r) :
    PaletteChoices 3 (ExternalOK A S old s) := by
  obtain ⟨b, c, hextra⟩ := through_extra_label_cover hadj hsub s p old
  refine external_choices_of_cover [old p] [b, c, old q, old r] ?_ ?_ (by
    change 3 + 3 * 1 + 4 ≤ 10
    decide)
  · intro j hj hsj
    simp [hp j hj hsj]
  · intro t j hj hst htj hsj
    rcases hcov t hst with rfl | rfl | rfl
    · simp [hq j hj htj]
    · simp [hr j hj htj]
    · rcases hextra j hst htj hsj with hb | hc
      · simp [hb]
      · simp [hc]

/-- Adjacent degree-two vertices can be deleted and their labels restored. -/
theorem no_adjacent_degree_two (hadj : Adj n A) (hsub : Subcubic n A)
    (hdel : AllProperDeletionsLabelable A) (hbad : ¬ L21Labeling n A) :
    NoAdjacentDegreeTwo A := by
  intro u v huv hdu hdv
  have hvu := hadj.1 u v huv
  have huvne := twoPath_interior_distinct_left hadj huv
  obtain ⟨p, hucover⟩ := two_neighbors_from hdu huv
  obtain ⟨q, hvcover⟩ := two_neighbors_from hdv hvu
  let S : Vertex n → Prop := fun t => t = u ∨ t = v
  have huS : S u := Or.inl rfl
  have hvS : S v := Or.inr rfl
  have hup := outside_eq_of_one_inside hvS hucover
  have hvq := outside_eq_of_one_inside huS hvcover
  obtain ⟨old, hout⟩ := hdel S ⟨u, huS⟩
  have hU := endpoint_choices hadj hsub old hucover hup hvq
  have hV := endpoint_choices hadj hsub old hvcover hvq hup
  obtain ⟨cs, _, hcs⟩ := hU
  let x := cs 0
  have hx := hcs 0
  obtain ⟨y, hy, hyx⟩ := palette_four_far hV x
  let inside : Vertex n → Fin 10 := fun t => if t = u then x else y
  have hiu : inside u = x := by simp [inside]
  have hiv : inside v = y := by simp [inside, Ne.symm huvne]
  apply hbad
  refine extend_from_external_lists hadj old inside hout ?_ ?_ ?_ ?_
  · intro s i j hs hi hj hsi hsj
    change s = u ∨ s = v at hs
    rcases hs with rfl | rfl
    · exact (hup i hi hsi).trans (hup j hj hsj).symm
    · exact (hvq i hi hsi).trans (hvq j hj hsj).symm
  · intro s hs
    change s = u ∨ s = v at hs
    rcases hs with rfl | rfl
    · rw [hiu]
      exact hx
    · rw [hiv]
      exact hy
  · intro i j hi hj hij
    change i = u ∨ i = v at hi
    change j = u ∨ j = v at hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hadj.2 _ hij)
    · rw [hiu, hiv]
      exact farTwo_symm hyx
    · rw [hiv, hiu]
      exact hyx
    · exact False.elim (hadj.2 _ hij)
  · intro i t j hi hj _ _ hij
    change i = u ∨ i = v at hi
    change j = u ∨ j = v at hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hij rfl)
    · rw [hiu, hiv]
      exact Ne.symm (farTwo_distinct hyx)
    · rw [hiv, hiu]
      exact farTwo_distinct hyx
    · exact False.elim (hij rfl)

/-- A two-edge path between distinct degree-two vertices can be deleted and
its labels restored. Only triangle exclusion is used from `NoShortCycles`. -/
theorem no_two_path_degree_two (hadj : Adj n A) (hsub : Subcubic n A)
    (hshort : NoShortCycles n A) (hdel : AllProperDeletionsLabelable A)
    (hbad : ¬ L21Labeling n A) : NoTwoPathDegreeTwo A := by
  intro u w v huw hwv huvne hdu hdv
  have hwu := hadj.1 u w huw
  have hvw := hadj.1 w v hwv
  have huwne := twoPath_interior_distinct_left hadj huw
  have hwvne := twoPath_interior_distinct_right hadj hwv
  have hnoUV := distinct_twoPath_has_no_edge_shortcut hadj hshort huw hwv huvne
  have hnoVU : ¬ A v u := fun hvu => hnoUV (hadj.1 v u hvu)
  obtain ⟨p, hucover⟩ := two_neighbors_from hdu huw
  obtain ⟨q, hwcover⟩ := three_neighbors_from hsub huvne hwu hwv
  obtain ⟨r, hvcover⟩ := two_neighbors_from hdv hvw
  let S : Vertex n → Prop := fun t => t = u ∨ t = w ∨ t = v
  have huS : S u := Or.inl rfl
  have hwS : S w := Or.inr (Or.inl rfl)
  have hvS : S v := Or.inr (Or.inr rfl)
  have hup := outside_eq_of_one_inside hwS hucover
  have hwq := outside_eq_of_two_inside huS hvS hwcover
  have hvr := outside_eq_of_one_inside hwS hvcover
  obtain ⟨old, hout⟩ := hdel S ⟨u, huS⟩
  have hU := endpoint_choices hadj hsub old hucover hup hwq
  have hW := center_choices hadj hsub old hwcover hwq hup hvr
  have hV := endpoint_choices hadj hsub old hvcover hvr hwq
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩ := palette_path_three hU hW hV
  let inside : Vertex n → Fin 10 := fun t => if t = u then x else if t = w then y else z
  have hiu : inside u = x := by simp [inside]
  have hiw : inside w = y := by simp [inside, Ne.symm huwne]
  have hiv : inside v = z := by simp [inside, Ne.symm huvne, Ne.symm hwvne]
  apply hbad
  refine extend_from_external_lists hadj old inside hout ?_ ?_ ?_ ?_
  · intro s i j hs hi hj hsi hsj
    change s = u ∨ s = w ∨ s = v at hs
    rcases hs with rfl | rfl | rfl
    · exact (hup i hi hsi).trans (hup j hj hsj).symm
    · exact (hwq i hi hsi).trans (hwq j hj hsj).symm
    · exact (hvr i hi hsi).trans (hvr j hj hsj).symm
  · intro s hs
    change s = u ∨ s = w ∨ s = v at hs
    rcases hs with rfl | rfl | rfl
    · rw [hiu]
      exact hx
    · rw [hiw]
      exact hy
    · rw [hiv]
      exact hz
  · intro i j hi hj hij
    change i = u ∨ i = w ∨ i = v at hi
    change j = u ∨ j = w ∨ j = v at hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact False.elim (hadj.2 _ hij)
    · rw [hiu, hiw]
      exact hxy
    · exact False.elim (hnoUV hij)
    · rw [hiw, hiu]
      exact farTwo_symm hxy
    · exact False.elim (hadj.2 _ hij)
    · rw [hiw, hiv]
      exact hyz
    · exact False.elim (hnoVU hij)
    · rw [hiv, hiw]
      exact farTwo_symm hyz
    · exact False.elim (hadj.2 _ hij)
  · intro i t j hi hj _ _ hij
    change i = u ∨ i = w ∨ i = v at hi
    change j = u ∨ j = w ∨ j = v at hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · rw [hiu, hiw]
      exact farTwo_distinct hxy
    · rw [hiu, hiv]
      exact hxz
    · rw [hiw, hiu]
      exact Ne.symm (farTwo_distinct hxy)
    · exact False.elim (hij rfl)
    · rw [hiw, hiv]
      exact farTwo_distinct hyz
    · rw [hiv, hiu]
      exact Ne.symm hxz
    · rw [hiv, hiw]
      exact Ne.symm (farTwo_distinct hyz)
    · exact False.elim (hij rfl)

end Arena.P002Foundations
end Flattened_Arena_SmallConfigurations

-- Source: Arena.SmallOrder
section Flattened_Arena_SmallOrder
                          

/-!
# Elementary small-order labeling

When the vertex set has at most five points, doubling the vertex index gives
an L(2,1)-labeling. This base case does not use planarity or girth.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- Any symmetric irreflexive relation on at most five vertices is L(2,1)
labelable by `2 * vertex.val`. -/
theorem small_order_l21 {n : Nat} (A : Vertex n → Vertex n → Prop)
    (hadj : Adj n A) (hn : n ≤ 5) : L21Labeling n A := by
  let label : Vertex n → Fin 10 := fun v => ⟨2 * v.val, by have := v.isLt; omega⟩
  refine ⟨label, ?_, ?_⟩
  · intro u v huv
    have hne : u ≠ v := by
      intro he
      subst v
      exact hadj.2 u huv
    have hval : u.val ≠ v.val := fun he => hne (Fin.ext he)
    simp [label]
    omega
  · intro u w v huw hwv hne hlabel
    have hval : u.val = v.val := by
      have hv := congrArg Fin.val hlabel
      dsimp [label] at hv
      omega
    exact hne (Fin.ext hval)

end Arena.P002Foundations
end Flattened_Arena_SmallOrder

-- Source: Arena.InducedRestrictionMilestones
section Flattened_Arena_InducedRestrictionMilestones
                 

/-!
# Induced-subgraph restriction milestone statements

This file records the local graph-theoretic restriction milestone for an
injective vertex map. It deliberately makes no claim that `PlaneMap` is
preserved: that rotation/face-certificate restriction remains a separate open
obligation.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- Pull back adjacency along a vertex injection to form an induced subgraph. -/
def inducedAdj {m n : Nat} (embed : Vertex m → Vertex n)
    (A : Vertex n → Vertex n → Prop) (u v : Vertex m) : Prop :=
  A (embed u) (embed v)

/-- Local graph hypotheses and any existing L(2,1)-labeling restrict along an
injective induced-subgraph embedding. This is the milestone statement proved in
`InducedRestriction.lean`; it does not include a restricted `PlaneMap`. -/
def induced_restriction_statement {m n : Nat}
    (embed : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop) : Prop :=
  Function.Injective embed →
    Adj n A → Subcubic n A → NoShortCycles n A →
      Adj m (inducedAdj embed A) ∧
      Subcubic m (inducedAdj embed A) ∧
      NoShortCycles m (inducedAdj embed A) ∧
      (L21Labeling n A → L21Labeling m (inducedAdj embed A))

end Arena.P002Foundations
end Flattened_Arena_InducedRestrictionMilestones

-- Source: Arena.InducedRotation
section Flattened_Arena_InducedRotation
                        
                                         

/-!
# Rotation systems on induced subgraphs

Restricting a rotation by first return gives a genuine rotation system on any
induced subgraph. This does not claim that the old facial-orbit partition
restricts; face orbits must be reconstructed and Euler characteristic still
needs a separate proof.
-/

namespace Arena.P002Foundations

open Arena.Spec

variable {m n : Nat} {A : Vertex n → Vertex n → Prop} {e : Vertex m → Vertex n}

/-- The image of an induced-subgraph dart in the ambient dart type. -/
def inducedDart (e : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop)
    (d : Dart m (inducedAdj e A)) : Dart n A :=
  ⟨(e (tail d), e (head d)), d.2⟩

theorem inducedDart_inj (he : Function.Injective e) :
    Function.Injective (inducedDart e A) := by
  intro x y h
  exact Subtype.ext (Prod.ext (he (congrArg tail h)) (he (congrArg head h)))

/-- Construct the induced rotation by first return. It is a bijection, remains
at each dart's tail, and is one cycle on the darts at each induced vertex. -/
theorem induced_rotation_firstReturn (he : Function.Injective e)
    (p : Dart n A → Dart n A) (hp : Function.Injective p)
    (ht : ∀ d, tail (p d) = tail d)
    (hc : ∀ d d', tail d = tail d' → ∃ k, iterateMap p k d = d') :
    ∃ q : Dart m (inducedAdj e A) → Dart m (inducedAdj e A),
      FirstReturn p (inducedDart e A) q ∧ Function.Injective q ∧
      (∀ d, ∃ d', q d' = d) ∧ (∀ d, tail (q d) = tail d) ∧
      (∀ d d', tail d = tail d' → ∃ k, iterateMap q k d = d') := by
  have per (d : Dart n A) : ∃ k, 0 < k ∧ iterateMap p k d = d := by
    obtain ⟨j, hj⟩ := hc (p d) d (ht d)
    exact ⟨j + 1, by omega, hj⟩
  obtain ⟨q, h⟩ := firstReturn_exists (inducedDart e A) per
  have hi : Function.Injective (inducedDart e A) := inducedDart_inj he
  refine ⟨q, h, h.inj hp hi, h.surj hi per, ?_, ?_⟩
  · intro d
    obtain ⟨k, ⟨_, hk⟩, _⟩ := h d
    apply he
    change tail (inducedDart e A (q d)) = tail (inducedDart e A d)
    rw [← hk]
    exact (iterateMap_commute p tail id ht k (inducedDart e A d)).trans
      (iterateMap_fixed_of_fixed id _ rfl k)
  · intro d d' hd
    exact (h.orbit_iff hi d d').mpr (hc _ _ (congrArg e hd))

/-- Any injection pulling back an ambient `RotationSystem` yields one on the
induced relation. -/
theorem induced_rotationSystem (he : Function.Injective e)
    (h : RotationSystem n A) : RotationSystem m (inducedAdj e A) := by
  obtain ⟨p, hp, _, ht, hc⟩ := h
  obtain ⟨q, _, qi, qs, qt, qc⟩ := induced_rotation_firstReturn he p hp ht hc
  exact ⟨q, fun _ _ hxy => qi hxy, qs, qt, qc⟩

/-- A `PlaneMap` contains an ambient rotation system, so its rotation part
restricts to every induced subgraph. The per-component Euler/face certificate
is intentionally not asserted here. -/
theorem inducedRotation_of_planeMap (he : Function.Injective e)
    (hs : ∀ x y, A x y → A y x) (h : PlaneMap n A hs) :
    RotationSystem m (inducedAdj e A) := by
  obtain ⟨p, hp, ps, ht, hc, _⟩ := h
  exact induced_rotationSystem he ⟨p, hp, ps, ht, hc⟩

end Arena.P002Foundations
end Flattened_Arena_InducedRotation

-- Source: Arena.PartialReverseOrbit
section Flattened_Arena_PartialReverseOrbit
                             
                           
                             

/-!
# Orbit-code tools for partial reversal

These lemmas specialize finite orbit coding and transposition counts to a
partial reversal of darts. In particular, if the toggled dart's endpoint
vertices lie in distinct active graph components, its two darts lie in
distinct old face orbits, so the face-orbit count drops by exactly one.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- If the active darts are exactly the embedded states and reversal preserves
that subset, the partial-reversal permutation's first return is the ambient
rotation's first return followed by reversal on the embedded subset. -/
theorem firstReturn_partialReverse {α β : Type} {p rev : α → α} {e : β → α}
    {q r : β → β} (h : FirstReturn p e q) (active : α → Prop)
    [DecidablePred active]
    (hactive : ∀ x, active (e x))
    (hactive_iff : ∀ z, active z ↔ ∃ x, z = e x)
    (hrev : ∀ x, rev (e x) = e (r x)) :
    FirstReturn (fun z => p (partialReverse rev active z)) e (fun x => q (r x)) := by
  apply h.transfer
  · intro x
    simp [partialReverse, hactive x, hrev x]
  · intro z hz
    have hnot : ¬ active z := fun ha =>
      match (hactive_iff z).1 ha with
      | ⟨x, hx⟩ => hz ⟨x, hx⟩
    simp [partialReverse, hnot]

/-- The exact orbit relation on an active subset agrees with the first-return
face step `q ∘ r`. -/
theorem firstReturn_partialReverse_orbit_iff {α β : Type} {p rev : α → α}
    {e : β → α} {q r : β → β} (h : FirstReturn p e q)
    (active : α → Prop) [DecidablePred active]
    (hactive : ∀ x, active (e x))
    (hactive_iff : ∀ z, active z ↔ ∃ x, z = e x)
    (hrev : ∀ x, rev (e x) = e (r x))
    (he : Function.Injective e) (x y : β) :
    (∃ k, iterateMap (fun x => q (r x)) k x = y) ↔
      ∃ k, iterateMap (fun z => p (partialReverse rev active z)) k (e x) = e y := by
  exact (firstReturn_partialReverse h active hactive hactive_iff hrev).orbit_iff he x y

/-- A single paired toggle changes the finite orbit count by exactly one in
one direction or the other. -/
theorem partialReverse_count_change {α : Type} {m n : Nat} (rot rev : α → α)
    (active active' : α → Prop) [DecidablePred active] [DecidablePred active']
    (a b : α) (hab : rev a = b) (hba : rev b = a) (hne : a ≠ b)
    (ha : ¬ active a) (hb : ¬ active b) (ha' : active' a) (hb' : active' b)
    (hother : ∀ x, x ≠ a → x ≠ b → (active' x ↔ active x))
    (c : OrbitCode (fun x => rot (partialReverse rev active x)) m)
    (d : OrbitCode (fun x => rot (partialReverse rev active' x)) n) :
    n + 1 = m ∨ m + 1 = n := by
  have hc := (partialReverse_edge_switch rot rev active active' a b hab hba ha hb ha' hb' hother)
    |>.count_change hne c d
  rcases hc with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Every partial-reversal face permutation on a finite listing has a finite
orbit code. -/
theorem partialReverse_code_exists {α : Type} (S : Listing α) (rot rev : α → α)
    (active : α → Prop) [DecidablePred active] (hp : Function.Injective rot)
    (hinv : ∀ x, rev (rev x) = x) (hactive : ∀ x, active (rev x) ↔ active x) :
    ∃ m, Nonempty (OrbitCode (fun x => rot (partialReverse rev active x)) m) :=
  orbitCode_exists S (hp.comp (partialReverse_injective rev active hinv hactive))

/-- Any quantity invariant along rotation and along active reversal edges is
constant on each face orbit of the partial-reversal map. -/
theorem partialReverse_code_const {α γ : Type} {m : Nat} {rot rev : α → α}
    {active : α → Prop} [DecidablePred active]
    (c : OrbitCode (fun x => rot (partialReverse rev active x)) m)
    (u : α → γ) (ht : ∀ x, u (rot x) = u x)
    (he : ∀ x, active x → u (rev x) = u x) {a b : α}
    (h : c.code a = c.code b) : u a = u b := by
  apply c.const u _ h
  intro x
  rw [ht]
  by_cases hx : active x
  · simpa [partialReverse, hx] using he x hx
  · simp [partialReverse, hx]

/-- Every face orbit of a partial-reversal map stays in one component of the
active graph: the tail either remains fixed or moves along an active edge. -/
theorem partialReverse_reachable {n m : Nat} {A E : Vertex n → Vertex n → Prop}
    {hs : ∀ u v, A u v → A v u} {rot : Dart n A → Dart n A}
    {active : Dart n A → Prop} [DecidablePred active]
    (ht : ∀ x, tail (rot x) = tail x)
    (he : ∀ x, active x → E (tail x) (head x))
    (c : OrbitCode (fun x => rot (partialReverse (reverseDart hs) active x)) m)
    {a b : Dart n A} (h : c.code a = c.code b) :
    Reachable n E (tail a) (tail b) := by
  obtain ⟨k, rfl⟩ := (c.exactOrbit a b).mp h
  clear h
  induction k generalizing a with
  | zero => exact Reachable.refl _
  | succ k ih =>
    refine reachable_trans ?_ (ih (a := rot (partialReverse (reverseDart hs) active a)))
    rw [ht]
    by_cases hx : active a
    · simpa [partialReverse, hx] using
        (Reachable.step (Reachable.refl _) (he a hx))
    · simp [partialReverse, hx]
      exact Reachable.refl _

/-- A toggled edge joining distinct active graph components has its two darts
in distinct old face orbits, hence the face-orbit count decreases by one. -/
theorem partialReverse_count_bridge {n m l : Nat} {A E : Vertex n → Vertex n → Prop}
    {hs : ∀ u v, A u v → A v u} {rot : Dart n A → Dart n A}
    {active active' : Dart n A → Prop} [DecidablePred active] [DecidablePred active']
    (ht : ∀ x, tail (rot x) = tail x)
    (he : ∀ x, active x → E (tail x) (head x))
    (a : Dart n A) (hne : ¬ Reachable n E (tail a) (head a))
    (s : SwappedAt (fun x => rot (partialReverse (reverseDart hs) active x))
      (fun x => rot (partialReverse (reverseDart hs) active' x)) a (reverseDart hs a))
    (c : OrbitCode (fun x => rot (partialReverse (reverseDart hs) active x)) m)
    (d : OrbitCode (fun x => rot (partialReverse (reverseDart hs) active' x)) l) :
    l + 1 = m :=
  s.count_merge c d (fun h => hne (partialReverse_reachable ht he c h))

end Arena.P002Foundations
end Flattened_Arena_PartialReverseOrbit

-- Source: Arena.ComponentActivation
section Flattened_Arena_ComponentActivation
                            
                                
                        
                            

/-! An induced component can be activated inside an ambient rotation while
leaving every other edge inactive. This file identifies the active support,
edges and face orbits with those of the selected component. -/

namespace Arena.P002Foundations

open Arena.Spec

variable {m n : Nat} {A : Vertex n → Vertex n → Prop}
  {e : Vertex m → Vertex n} {r : Vertex m}

/-- The ambient edges which are images of edges in the induced root component. -/
def componentActivation (e : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop)
    (r : Vertex m) (u v : Vertex n) : Prop :=
  ∃ x y : Vertex m, e x = u ∧ e y = v ∧
    Reachable m (inducedAdj e A) r x ∧ inducedAdj e A x y

theorem componentActivation_sub (u v : Vertex n) (h : componentActivation e A r u v) : A u v := by
  obtain ⟨x, y, rfl, rfl, _, hxy⟩ := h
  exact hxy

theorem componentActivation_symm (hs : ∀ u v, A u v → A v u) (u v : Vertex n)
    (h : componentActivation e A r u v) : componentActivation e A r v u := by
  obtain ⟨x, y, hx, hy, hrx, hxy⟩ := h
  exact ⟨y, x, hy, hx, Reachable.step hrx hxy, hs _ _ hxy⟩

theorem induced_reachable_image {x y : Vertex m} (h : Reachable m (inducedAdj e A) x y) :
    Reachable n A (e x) (e y) := by
  induction h with
  | refl => exact Reachable.refl _
  | step _ h ij => exact Reachable.step ij h

theorem componentActivation_subset_ambient_component (u v : Vertex n)
    (h : componentActivation e A r u v) : componentActivation id A (e r) u v := by
  obtain ⟨x, y, hx, hy, hrx, hxy⟩ := h
  exact ⟨e x, e y, hx, hy, induced_reachable_image hrx, hxy⟩

private theorem reachable_activation {x y : Vertex m}
    (hrx : Reachable m (inducedAdj e A) r x) (hxy : Reachable m (inducedAdj e A) x y) :
    Reachable n (componentActivation e A r) (e x) (e y) := by
  induction hxy with
  | refl => exact Reachable.refl _
  | step hpath hedge ih =>
    exact Reachable.step ih ⟨_, _, rfl, rfl, reachable_trans hrx hpath, hedge⟩

theorem componentActivation_support_connected (hs : ∀ u v, A u v → A v u)
    (u v : Vertex n) (hu : ∃ w, componentActivation e A r u w)
    (hv : ∃ w, componentActivation e A r v w) :
    Reachable n (componentActivation e A r) u v := by
  obtain ⟨_, x, _, rfl, _, hrx, _⟩ := hu
  obtain ⟨_, y, _, rfl, _, hry, _⟩ := hv
  exact reachable_trans
    (reachable_symm (componentActivation_symm hs) (reachable_activation (Reachable.refl _) hrx))
    (reachable_activation (Reachable.refl _) hry)

theorem componentActivation_nonempty
    (hr : ∃ v, inducedAdj e A r v) : ∃ u v, componentActivation e A r u v := by
  obtain ⟨v, hv⟩ := hr
  exact ⟨e r, e v, r, v, rfl, rfl, Reachable.refl _, hv⟩

private theorem hasFiniteCard_bij_image {α β : Type} {k : Nat}
    (h : HasFiniteCard α k) (f : α → β) (hi : Function.Injective f)
    (hs : ∀ y, ∃ x, f x = y) : HasFiniteCard β k := by
  obtain ⟨enc, ei, es⟩ := h
  let g := fun y => Classical.choose (hs y)
  have hg (y : β) : f (g y) = y := Classical.choose_spec (hs y)
  refine ⟨fun y => enc (g y), ?_, ?_⟩
  · intro x y hxy
    exact (hg x).symm.trans ((congrArg f (ei _ _ hxy)).trans (hg y))
  · intro i
    obtain ⟨x, hx⟩ := es i
    exact ⟨f x, (congrArg enc (hi (hg (f x)))).trans hx⟩

theorem componentActivation_support_card {k : Nat} (he : Function.Injective e)
    (hs : ∀ u v, A u v → A v u) (hr : ∃ v, inducedAdj e A r v)
    (hc : HasFiniteCard (ComponentVertices m (inducedAdj e A) r) k) :
    HasFiniteCard {u : Vertex n // ∃ v, componentActivation e A r u v} k := by
  have hneigh (x : ComponentVertices m (inducedAdj e A) r) :
      ∃ y, inducedAdj e A x.val y := by
    obtain ⟨x, hx⟩ := x
    cases hx with
    | refl => exact hr
    | step _ h => exact ⟨_, hs _ _ h⟩
  let f (x : ComponentVertices m (inducedAdj e A) r) :
      {u : Vertex n // ∃ v, componentActivation e A r u v} :=
    ⟨e x.val, by
      obtain ⟨y, hxy⟩ := hneigh x
      exact ⟨e y, x.val, y, rfl, rfl, x.property, hxy⟩⟩
  refine hasFiniteCard_bij_image hc f ?_ ?_
  · intro x y h
    exact Subtype.ext (he (congrArg Subtype.val h))
  · rintro ⟨u, v, x, _, hx, _, hrx, _⟩
    exact ⟨⟨x, hrx⟩, Subtype.ext hx⟩

/-- Send a canonical component edge to the canonical ordering of its image. -/
private def componentActivationEdge (he : Function.Injective e) (hA : Adj n A)
    (a : ComponentEdge m (inducedAdj e A) r) :
    {p : Vertex n × Vertex n // p.1.val < p.2.val ∧ componentActivation e A r p.1 p.2} :=
  if h : (e a.val.1).val < (e a.val.2).val then
    ⟨(e a.val.1, e a.val.2), h, a.val.1, a.val.2, rfl, rfl, a.property.2.2, a.property.2.1⟩
  else
    have hne : (e a.val.1).val ≠ (e a.val.2).val := fun hh =>
      (Nat.ne_of_lt a.property.1) (congrArg Fin.val (he (Fin.ext hh)))
    ⟨(e a.val.2, e a.val.1), (by change (e a.val.2).val < (e a.val.1).val; omega),
     a.val.2, a.val.1, rfl, rfl,
     Reachable.step a.property.2.2 a.property.2.1, hA.1 _ _ a.property.2.1⟩

theorem componentActivation_edge_card {k : Nat} (he : Function.Injective e) (hA : Adj n A)
    (hc : HasFiniteCard (ComponentEdge m (inducedAdj e A) r) k) :
    HasFiniteCard {p : Vertex n × Vertex n //
      p.1.val < p.2.val ∧ componentActivation e A r p.1 p.2} k := by
  refine hasFiniteCard_bij_image hc (componentActivationEdge he hA) ?_ ?_
  · intro a b hab
    have hv := congrArg Subtype.val hab
    have ha := a.property.1
    have hb := b.property.1
    by_cases h₁ : (e a.val.1).val < (e a.val.2).val <;>
      by_cases h₂ : (e b.val.1).val < (e b.val.2).val
    · simp only [componentActivationEdge, dite_eq_left h₁, dite_eq_left h₂, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (he hv.1) (he hv.2))
    · simp only [componentActivationEdge, dite_eq_left h₁, dite_eq_right h₂, Prod.mk.injEq] at hv
      have hleft := congrArg Fin.val (he hv.1)
      have hright := congrArg Fin.val (he hv.2)
      omega
    · simp only [componentActivationEdge, dite_eq_right h₁, dite_eq_left h₂, Prod.mk.injEq] at hv
      have hleft := congrArg Fin.val (he hv.1)
      have hright := congrArg Fin.val (he hv.2)
      omega
    · simp only [componentActivationEdge, dite_eq_right h₁, dite_eq_right h₂, Prod.mk.injEq] at hv
      exact Subtype.ext (Prod.ext (he hv.2) (he hv.1))
  · rintro ⟨⟨u, v⟩, huv, x, y, hx, hy, hrx, hxy⟩
    change e x = u at hx
    change e y = v at hy
    subst u
    subst v
    by_cases hxyLt : x.val < y.val
    · let a : ComponentEdge m (inducedAdj e A) r := ⟨(x, y), hxyLt, hxy, hrx⟩
      refine ⟨a, Subtype.ext ?_⟩
      have h : (e x).val < (e y).val := huv
      simp [a, componentActivationEdge, h]
    · have hne : x.val ≠ y.val := fun h => hA.2 _ (by
        have heq : x = y := Fin.ext h
        have hxy' : A (e x) (e y) := hxy
        rwa [heq] at hxy')
      let a : ComponentEdge m (inducedAdj e A) r :=
        ⟨(y, x), by change y.val < x.val; omega, hA.1 _ _ hxy, Reachable.step hrx hxy⟩
      refine ⟨a, Subtype.ext ?_⟩
      have h : ¬ (e y).val < (e x).val := Nat.lt_asymm huv
      simp [a, componentActivationEdge, h]

/-- The active darts are exactly the images of the induced component darts. -/
def componentActivationDart (e : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop)
    (r : Vertex m) (d : ComponentDart m (inducedAdj e A) r) : Dart n A :=
  inducedDart e A d.val

theorem componentActivationDart_image (d : Dart n A) :
    (∃ x, componentActivationDart e A r x = d) ↔ componentActivation e A r (tail d) (head d) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨tail x.val, head x.val, rfl, rfl, x.property, x.val.property⟩
  · rintro ⟨x, y, hx, hy, hrx, hxy⟩
    exact ⟨⟨⟨(x, y), hxy⟩, hrx⟩, Subtype.ext (Prod.ext hx hy)⟩

/-- On active darts, partial faces are exactly the face orbits of the
first-return rotation, not restrictions of the old ambient face codes. -/
theorem componentActivation_orbit_iff (he : Function.Injective e) (hs : ∀ u v, A u v → A v u)
    {p : Dart n A → Dart n A} {q : Dart m (inducedAdj e A) → Dart m (inducedAdj e A)}
    (hfr : FirstReturn p (inducedDart e A) q)
    (qt : ∀ d, tail (q d) = tail d)
    (x y : ComponentDart m (inducedAdj e A) r) :
    (∃ k, iterateMap (FaceStep (fun u v h => hs (e u) (e v) h) q) k x.val = y.val) ↔
      ∃ k, iterateMap (partialStep hs p (componentActivation e A r)) k
        (componentActivationDart e A r x) = componentActivationDart e A r y := by
  classical
  let hs' : ∀ u v, inducedAdj e A u v → inducedAdj e A v u :=
    fun u v h => hs (e u) (e v) h
  let j := componentActivationDart e A r
  let q' (d : ComponentDart m (inducedAdj e A) r) : ComponentDart m (inducedAdj e A) r :=
    ⟨q d.val, by rw [qt]; exact d.property⟩
  have hq' : FirstReturn p j q' := by
    intro d
    obtain ⟨k, hk, hmin⟩ := hfr d.val
    exact ⟨k, hk, fun l hl ⟨z, hz⟩ => hmin l hl ⟨z.val, hz⟩⟩
  have hfrFace : FirstReturn (partialStep hs p (componentActivation e A r)) j
      (componentFaceStep hs' q r qt) := by
    apply hq'.transfer (r := reverseDart_component_mem hs')
    · intro d
      have hact := (componentActivationDart_image (j d)).mp ⟨d, rfl⟩
      change p (partialReverse (reverseDart hs)
        (fun d => componentActivation e A r (tail d) (head d)) (j d)) = _
      rw [partialReverse, ite_eq_left hact]
      rfl
    · intro d hmiss
      have hact (h : componentActivation e A r (tail d) (head d)) : False := by
        obtain ⟨z, hz⟩ := (componentActivationDart_image d).mpr h
        exact hmiss ⟨z, hz.symm⟩
      change p (partialReverse (reverseDart hs)
        (fun d => componentActivation e A r (tail d) (head d)) d) = p d
      rw [partialReverse, ite_eq_right hact]
  have hji : Function.Injective j :=
    fun _ _ h => Subtype.ext (inducedDart_inj he h)
  refine Iff.trans ?_ (hfrFace.orbit_iff hji x y)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext ((componentFaceStep_iterate_val hs' q r qt k x).trans hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (componentFaceStep_iterate_val hs' q r qt k x).symm.trans (congrArg Subtype.val hk)⟩

end Arena.P002Foundations
end Flattened_Arena_ComponentActivation

-- Source: Arena.EulerDefect
section Flattened_Arena_EulerDefect
          

/-!
# Arithmetic of the partial-map Euler defect

This module verifies the numerical effect of the two possible face-orbit
changes under edge activation. It is arithmetic only and makes no graph or
topological existence claim.
-/

namespace Arena.P002Foundations

/-- Integer Euler defect for vertex, face, edge, and component counts. -/
def eulerDefect (v f e c : Nat) : Int :=
  (v : Int) + (f : Int) - (e : Int) - 2 * (c : Int)

/-- A bridge activation preserving the partial Euler defect: faces decrease by
one, edge count increases by one, and component count decreases by one. -/
theorem eulerDefect_bridge (v f e c f' e' c' : Nat)
    (hf : f = f' + 1) (he : e' = e + 1) (hc : c = c' + 1) :
    eulerDefect v f' e' c' = eulerDefect v f e c := by
  simp only [eulerDefect]
  omega

/-- A nonbridge activation with a split of a face orbit preserves the defect. -/
theorem eulerDefect_split (v f e c f' e' : Nat)
    (hf : f' = f + 1) (he : e' = e + 1) :
    eulerDefect v f' e' c = eulerDefect v f e c := by
  simp only [eulerDefect]
  omega

/-- A nonbridge activation that merges two face orbits reduces the defect by
two. -/
theorem eulerDefect_merge (v f e c f' e' : Nat)
    (hf : f = f' + 1) (he : e' = e + 1) :
    eulerDefect v f' e' c + 2 = eulerDefect v f e c := by
  simp only [eulerDefect]
  omega

/-- Each local edge step is nonincreasing in the Euler defect. -/
theorem eulerDefect_step_le (v f e c f' e' c' : Nat)
    (hstep : (f' = f + 1 ∧ e' = e + 1 ∧ c' = c) ∨
      (f = f' + 1 ∧ e' = e + 1 ∧ c' = c) ∨
      (f = f' + 1 ∧ e' = e + 1 ∧ c = c' + 1)) :
    eulerDefect v f' e' c' ≤ eulerDefect v f e c := by
  rcases hstep with ⟨hf, he, hc⟩ | ⟨hf, he, hc⟩ | ⟨hf, he, hc⟩
  · subst c'
    have heq := eulerDefect_split v f e c f' e' hf he
    omega
  · subst c'
    have heq := eulerDefect_merge v f e c f' e' hf he
    omega
  · have heq := eulerDefect_bridge v f e c f' e' c' hf he hc
    omega

end Arena.P002Foundations
end Flattened_Arena_EulerDefect

-- Source: Arena.PartialStepDefect
section Flattened_Arena_PartialStepDefect
                           
                        
                        

/-!
# Local monotonicity of the partial-map Euler defect

Combines the finite face-orbit change with the exact connected-component
count change for one edge insertion. The resulting defect is nonincreasing
at each local transition; a prefix induction and the PlaneMap endpoint
normalization are still separate obligations.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- One edge insertion never increases the Euler defect formed from the
ambient vertex count, partial face-orbit count, active edge count, and active
component count. -/
theorem partialStep_defect_nonincreasing {n : Nat}
    {A E : Vertex n → Vertex n → Prop} (hA : Adj n A)
    (rot : Dart n A → Dart n A)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hE : ∀ u v, E u v → E v u) (a : Dart n A)
    (hoff : ¬ E (tail a) (head a))
    {fOld fNew edgeOld edgeNew compOld compNew : Nat}
    (cOld : OrbitCode (partialStep hA.1 rot E) fOld)
    (cNew : OrbitCode
      (partialStep hA.1 rot (addPair E (tail a) (head a))) fNew)
    (hedge : edgeNew = edgeOld + 1)
    (ccOld : FiniteCode (Reachable n E) compOld)
    (ccNew : FiniteCode (Reachable n (addPair E (tail a) (head a))) compNew) :
    eulerDefect n fNew edgeNew compNew ≤ eulerDefect n fOld edgeOld compOld := by
  have s := partialStep_swapped hA.1 rot hE a hoff
  have dne : a ≠ reverseDart hA.1 a := by
      intro heq
      have he : tail a = head a := congrArg tail heq
      have hloop : A (tail a) (head a) := a.property
      rw [he] at hloop
      exact hA.2 _ hloop
  have hface : fOld + 1 = fNew ∨ fNew + 1 = fOld := s.count_change dne cOld cNew
  have hcomp := addPair_component_count_change hE (tail a) (head a)
  obtain ⟨cm, cn, ⟨codeM⟩, ⟨codeN⟩, hsame, hmerge⟩ := hcomp
  have hcm : compOld = cm := finiteCode_card_eq ccOld codeM (fun _ _ => Iff.rfl)
  have hcn : compNew = cn := finiteCode_card_eq ccNew codeN (fun _ _ => Iff.rfl)
  by_cases hconn : Reachable n E (tail a) (head a)
  · have hc : compOld = compNew := by
      calc
        compOld = cm := hcm
        _ = cn := hsame hconn
        _ = compNew := hcn.symm
    rcases hface with hsplit | hmergeFace
    · simp only [eulerDefect]
      omega
    · simp only [eulerDefect]
      omega
  · have hc : compOld = compNew + 1 := by
      have h := hmerge hconn
      omega
    have hf : fNew + 1 = fOld :=
      s.count_merge cOld cNew (fun h => hconn (partialStep_reachable hrotTail cOld h))
    simp only [eulerDefect]
    omega

end Arena.P002Foundations
end Flattened_Arena_PartialStepDefect

-- Source: Arena.EdgeActivation
section Flattened_Arena_EdgeActivation
                              

/-!
# Finite active-edge traces

Active edges are listed by their increasing endpoint representative.  The
listing is deliberately built from the Core/Std list interface, so all edge
counts below are explicit finite-cardinality statements.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- The increasing representative of an active undirected edge. -/
def ActiveEdge (n : Nat) (E : Vertex n → Vertex n → Prop) :=
  {p : Vertex n × Vertex n // p.1.val < p.2.val ∧ E p.1 p.2}

/-- The finite listing of all increasing active edges. -/
noncomputable def activeEdgeListing (n : Nat) (E : Vertex n → Vertex n → Prop) :
    Listing (ActiveEdge n E) := by
  classical
  exact ((Listing.fin n).prod (Listing.fin n)).sub
    (fun p => p.1.val < p.2.val ∧ E p.1 p.2)

/-- The number of increasing active edges. -/
noncomputable def activeEdgeCard (n : Nat) (E : Vertex n → Vertex n → Prop) : Nat :=
  (activeEdgeListing n E).card

theorem activeEdgeCard_empty (n : Nat) :
    activeEdgeCard n (fun _ _ => False) = 0 := by
  have hnil : (activeEdgeListing n (fun _ _ => False)).xs = [] := by
    cases (activeEdgeListing n (fun _ _ => False)).xs with
    | nil => rfl
    | cons e _ => exact e.2.2.elim
  simp [activeEdgeCard, Listing.card, hnil]

private theorem activeEdgeCard_le_of_subrelation {n : Nat}
    {E F : Vertex n → Vertex n → Prop}
    (hEF : ∀ u v, E u v → F u v) :
    activeEdgeCard n E ≤ activeEdgeCard n F := by
  classical
  let s := activeEdgeListing n E
  let t := activeEdgeListing n F
  let f : ActiveEdge n E → ActiveEdge n F := fun e =>
    ⟨e.1, ⟨e.2.1, hEF _ _ e.2.2⟩⟩
  have hnd : (s.xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact s.nd.imp (fun h he => h (Subtype.ext
      (congrArg (fun e : ActiveEdge n F => e.1) he)))
  have hsub : s.xs.map f ⊆ t.xs := by
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact t.all (f x)
  have hlen := hnd.length_le_of_subset hsub
  simpa [activeEdgeCard, s, t, Listing.card] using hlen

/-- Activating one previously missing ordered representative adds exactly one
element to the active-edge listing. -/
theorem activeEdgeCard_addPair {n : Nat} {E : Vertex n → Vertex n → Prop}
    (u v : Vertex n) (huv : u.val < v.val) (hoff : ¬ E u v) :
    activeEdgeCard n (addPair E u v) = activeEdgeCard n E + 1 := by
  classical
  let s := activeEdgeListing n E
  let new : ActiveEdge n (addPair E u v) :=
    ⟨(u, v), ⟨huv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  let f : ActiveEdge n E → ActiveEdge n (addPair E u v) := fun e =>
    ⟨e.1, ⟨e.2.1, Or.inl e.2.2⟩⟩
  let t : Listing (ActiveEdge n (addPair E u v)) := {
    xs := new :: s.xs.map f
    nd := by
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨e, _, he⟩ := List.mem_map.mp h
        have hp : e.1 = (u, v) := congrArg Subtype.val he
        exact hoff (by simpa [hp] using e.2.2)
      · apply List.pairwise_map.mpr
        exact s.nd.imp (fun h he => h (Subtype.ext
          (congrArg (fun e : ActiveEdge n (addPair E u v) => e.1) he)))
    all := by
      intro e
      rcases e.2.2 with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · let a : ActiveEdge n E := ⟨e.1, ⟨e.2.1, h⟩⟩
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, s.all a, Subtype.ext rfl⟩)
      · have he : e = new := Subtype.ext (Prod.ext hx hy)
        exact he ▸ List.mem_cons_self
      · have : v.val < u.val := by simpa [hx, hy] using e.2.1
        omega }
  have hc := Listing.card_eq_of_same_type (activeEdgeListing n (addPair E u v)) t
  simpa [activeEdgeCard, s, t, Listing.card] using hc

private theorem orbitCode_card_eq {α : Type} {f : α → α} {m k : Nat}
    (c : OrbitCode f m) (d : OrbitCode f k) : m = k :=
  finiteCode_card_eq
    ⟨c.code, c.onto, c.exactOrbit⟩ ⟨d.code, d.onto, d.exactOrbit⟩
    (fun _ _ => Iff.rfl)

/-- Arbitrary subrelation monotonicity, obtained by serially activating missing
undirected edges and applying `partialStep_defect_nonincreasing` at each step. -/
theorem partialStep_defect_le_of_subrelation {n : Nat}
    {A E F : Vertex n → Vertex n → Prop} (hA : Adj n A)
    (rot : Dart n A → Dart n A) (hrotInj : Function.Injective rot)
    (hrotTail : ∀ d, tail (rot d) = tail d)
    (hE : ∀ u v, E u v → E v u) (hF : ∀ u v, F u v → F v u)
    (hEF : ∀ u v, E u v → F u v) (hFA : ∀ u v, F u v → A u v)
    {fOld fNew compOld compNew : Nat}
    (cOld : OrbitCode (partialStep hA.1 rot E) fOld)
    (cNew : OrbitCode (partialStep hA.1 rot F) fNew)
    (ccOld : FiniteCode (Reachable n E) compOld)
    (ccNew : FiniteCode (Reachable n F) compNew) :
    eulerDefect n fNew (activeEdgeCard n F) compNew ≤
      eulerDefect n fOld (activeEdgeCard n E) compOld := by
  classical
  generalize hdelta : activeEdgeCard n F - activeEdgeCard n E = delta
  induction delta using Nat.strongRecOn generalizing E fOld compOld with
  | ind delta ih =>
    by_cases hmissing : ∃ u v, u.val < v.val ∧ F u v ∧ ¬ E u v
    · obtain ⟨u, v, huv, huvF, huvE⟩ := hmissing
      let G : Vertex n → Vertex n → Prop := addPair E u v
      have hGF : ∀ x y, G x y → F x y := by
        intro x y h
        rcases h with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hEF x y h
        · exact hx ▸ hy ▸ huvF
        · exact hx ▸ hy ▸ hF u v huvF
      have hGsym : ∀ x y, G x y → G y x := addPair_symm hE u v
      have hcardG : activeEdgeCard n G = activeEdgeCard n E + 1 :=
        activeEdgeCard_addPair u v huv huvE
      have hlt : activeEdgeCard n F - activeEdgeCard n G < delta := by
        have hle := activeEdgeCard_le_of_subrelation hGF
        omega
      obtain ⟨fMid, ⟨cMid⟩⟩ := partialStep_code (E := G) hA.1 hrotInj hGsym
      obtain ⟨_, compMid, _, ⟨ccMid⟩, _, _⟩ := addPair_component_count_change hE u v
      let a : Dart n A := ⟨(u, v), hFA u v huvF⟩
      have hstep := partialStep_defect_nonincreasing hA rot hrotTail hE a huvE
        cOld cMid hcardG ccOld ccMid
      have hrest := ih _ hlt hGsym hGF cMid ccMid rfl
      exact Int.le_trans hrest hstep
    · have hsub (u v : Vertex n) (h : F u v) : E u v := by
        apply Classical.byContradiction
        intro hoff
        apply hmissing
        rcases Nat.lt_trichotomy u.val v.val with hlt | he | hgt
        · exact ⟨u, v, hlt, h, hoff⟩
        · have huv : u = v := Fin.ext he
          subst v
          exact (hA.2 u (hFA u u h)).elim
        · exact ⟨v, u, hgt, hF u v h, fun he => hoff (hE v u he)⟩
      have heq : E = F := funext fun u => funext fun v => propext ⟨hEF u v, hsub u v⟩
      subst E
      have hface := orbitCode_card_eq cOld cNew
      have hcomp := finiteCode_card_eq ccOld ccNew (fun _ _ => Iff.rfl)
      simp only [hface, hcomp, Int.le_refl]

end Arena.P002Foundations
end Flattened_Arena_EdgeActivation

-- Source: Arena.PartialFaceCount
section Flattened_Arena_PartialFaceCount
                        
                             

/-!
# Endpoint counts for partial face permutations

The partial face orbits not meeting an active dart are exactly the rotation
cycles at ambient nonisolated vertices with no active neighbor. The other
orbits are counted by any exact code on the active darts.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- The number of ambient vertices with at least one incident dart. -/
noncomputable def supportCard (n : Nat) (A : Vertex n → Vertex n → Prop) : Nat := by
  classical
  exact ((Listing.fin n).sub (fun u => ∃ w, A u w)).card

private theorem listing_card_of_bijective {α β : Type} (s : Listing α) (t : Listing β)
    (g : α → β) (hinj : Function.Injective g) (honto : ∀ y, ∃ x, g x = y) :
    s.card = t.card := by
  let inv (y : β) := Classical.choose (honto y)
  have right (y : β) : g (inv y) = y := Classical.choose_spec (honto y)
  exact s.card_bij t g inv (fun x => hinj (right (g x))) right

private theorem arenaFlat_PartialFaceCount_listing_partition_card {α : Type} (s : Listing α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (s.sub P).card + (s.sub (fun x => ¬ P x)).card = s.card := by
  rw [Listing.card_sub, Listing.card_sub]
  have hnot : (fun x => decide (¬ P x)) = (fun x => !decide (P x)) := by
    funext x
    by_cases h : P x <;> simp [h]
  rw [hnot]
  have aux (xs : List α) : (xs.filter (fun x => decide (P x))).length +
      (xs.filter (fun x => !decide (P x))).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : P a <;> simp [h] <;> omega
  exact aux s.xs

private theorem arenaFlat_PartialFaceCount_listing_fin_card (k : Nat) : (Listing.fin k).card = k := by
  simp [Listing.card, Listing.fin]

variable {n : Nat} {A E : Vertex n → Vertex n → Prop}
  {hs : ∀ u w, A u w → A w u} {rot : Dart n A → Dart n A}

private theorem partial_step_eq_rotation (d : Dart n A) (hd : ¬ E (tail d) (head d)) :
    partialStep hs rot E d = rot d := by
  simp [partialStep, partialReverse, hd]

private theorem partial_step_hits_of_rotation_hits (k : Nat) (d : Dart n A)
    (hk : E (tail (iterateMap rot k d)) (head (iterateMap rot k d))) :
    ∃ e, E (tail e) (head e) ∧ ∃ m, iterateMap (partialStep hs rot E) m d = e := by
  induction k generalizing d with
  | zero => exact ⟨d, hk, 0, rfl⟩
  | succ k ih =>
    by_cases hd : E (tail d) (head d)
    · exact ⟨d, hd, 0, rfl⟩
    · obtain ⟨e, he, m, hm⟩ := ih (rot d) hk
      refine ⟨e, he, m + 1, ?_⟩
      rw [iterateMap, partial_step_eq_rotation d hd, hm]

private theorem rotation_iterate_tail (ht : ∀ d, tail (rot d) = tail d)
    (k : Nat) (d : Dart n A) : tail (iterateMap rot k d) = tail d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => exact (ih (rot d)).trans (ht d)

private theorem dormant_iterate_eq_rotation (ht : ∀ d, tail (rot d) = tail d)
    (k : Nat) (d : Dart n A) (hd : ¬ ∃ w, E (tail d) w) :
    iterateMap (partialStep hs rot E) k d = iterateMap rot k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change iterateMap (partialStep hs rot E) k (partialStep hs rot E d) =
      iterateMap rot k (rot d)
    rw [partial_step_eq_rotation d (fun h => hd ⟨head d, h⟩)]
    exact ih (rot d) (by rw [ht]; exact hd)

/-- Partial face orbits are the active face orbits together with one rotation
cycle for each ambient nonisolated vertex having no active neighbor. -/
theorem partial_face_count {f F v : Nat} {β : Type} (hA : Adj n A)
    (rot : Dart n A → Dart n A) (ht : ∀ d, tail (rot d) = tail d)
    (ho : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (hEA : ∀ u w, E u w → A u w) (j : β → Dart n A)
    (hj : ∀ d, (∃ x, j x = d) ↔ E (tail d) (head d))
    (ac : FiniteCode (fun x y : β => ∃ k, iterateMap (partialStep hA.1 rot E) k (j x) = j y) f)
    (fc : OrbitCode (partialStep hA.1 rot E) F)
    (hsize : HasFiniteCard {u : Vertex n // ∃ w, E u w} v) :
    F + v = f + supportCard n A := by
  classical
  let hits (i : Fin F) := ∃ x, fc.code (j x) = i
  let hasEdge (u : {u : Vertex n // ∃ w, A u w}) := ∃ w, E u.val w
  let orbits := Listing.fin F
  let support := (Listing.fin n).sub (fun u => ∃ w, A u w)
  have compat (x y : β) : fc.code (j x) = fc.code (j y) ↔ ac.code x = ac.code y :=
    (fc.exactOrbit _ _).trans (ac.exact _ _).symm
  let arep (i : Fin f) := Classical.choose (ac.onto i)
  have ha (i : Fin f) : ac.code (arep i) = i := Classical.choose_spec (ac.onto i)
  let aorb (i : Fin f) : {i : Fin F // hits i} := ⟨fc.code (j (arep i)), arep i, rfl⟩
  have hactive : f = (orbits.sub hits).card := by
    rw [← arenaFlat_PartialFaceCount_listing_fin_card f]
    refine listing_card_of_bijective _ _ aorb ?_ ?_
    · intro i l h
      exact (ha i).symm.trans (((compat _ _).mp (congrArg Subtype.val h)).trans (ha l))
    · rintro ⟨i, x, hx⟩
      refine ⟨ac.code x, Subtype.ext ?_⟩
      exact ((compat _ _).mpr (ha _)).trans hx
  have tail_hits (d : Dart n A) (hd : ∃ w, E (tail d) w) : hits (fc.code d) := by
    obtain ⟨w, hw⟩ := hd
    let e : Dart n A := ⟨(tail d, w), hEA _ _ hw⟩
    obtain ⟨k, hk⟩ := ho d e rfl
    have hke : E (tail (iterateMap rot k d)) (head (iterateMap rot k d)) := by
      rw [hk]
      exact hw
    obtain ⟨b, hb, m, hm⟩ := partial_step_hits_of_rotation_hits (hs := hA.1) k d hke
    obtain ⟨x, hx⟩ := (hj b).mpr hb
    exact ⟨x, (congrArg fc.code hx).trans ((fc.exactOrbit d b).mpr ⟨m, hm⟩).symm⟩
  have no_tail_hits (d : Dart n A) (hd : ¬ ∃ w, E (tail d) w) : ¬ hits (fc.code d) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := (fc.exactOrbit d (j x)).mp hx.symm
    rw [dormant_iterate_eq_rotation (hs := hA.1) ht k d hd] at hk
    have he := (hj (j x)).mp ⟨x, rfl⟩
    rw [← hk, rotation_iterate_tail ht] at he
    exact hd ⟨_, he⟩
  let frep (i : Fin F) := Classical.choose (fc.onto i)
  have hf (i : Fin F) : fc.code (frep i) = i := Classical.choose_spec (fc.onto i)
  let dorb (i : {i : Fin F // ¬ hits i}) :
      {u : {u : Vertex n // ∃ w, A u w} // ¬ hasEdge u} :=
    ⟨⟨tail (frep i.val), head (frep i.val), (frep i.val).property⟩,
      fun h => i.property (hf i.val ▸ tail_hits _ h)⟩
  have hdormant : (orbits.sub (fun i => ¬ hits i)).card =
      (support.sub (fun u => ¬ hasEdge u)).card := by
    refine listing_card_of_bijective _ _ dorb ?_ ?_
    · intro i l h
      have he : tail (frep i.val) = tail (frep l.val) :=
        congrArg (fun u => u.val.val) h
      obtain ⟨k, hk⟩ := ho _ _ he
      have hno : ¬ ∃ w, E (tail (frep i.val)) w := (dorb i).property
      have hc := (fc.exactOrbit (frep i.val) (frep l.val)).mpr
        ⟨k, (dormant_iterate_eq_rotation (hs := hA.1) ht k _ hno).trans hk⟩
      exact Subtype.ext ((hf i.val).symm.trans (hc.trans (hf l.val)))
    · rintro ⟨⟨u, w, hAuw⟩, hEu⟩
      let d : Dart n A := ⟨(u, w), hAuw⟩
      let i : {i : Fin F // ¬ hits i} := ⟨fc.code d, no_tail_hits d hEu⟩
      refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
      have hn : ¬ ∃ w, E (tail d) w := hEu
      have hc : fc.code d = fc.code (frep i.val) := (hf i.val).symm
      obtain ⟨k, hk⟩ := (fc.exactOrbit d (frep i.val)).mp hc
      rw [dormant_iterate_eq_rotation (hs := hA.1) ht k d hn] at hk
      exact (congrArg tail hk).symm.trans (rotation_iterate_tail ht k d)
  let vsub (u : {u : Vertex n // ∃ w, E u w}) :
      {u : {u : Vertex n // ∃ w, A u w} // hasEdge u} :=
    ⟨⟨u.val, by obtain ⟨w, hw⟩ := u.property; exact ⟨w, hEA _ _ hw⟩⟩, u.property⟩
  have hv : v = (support.sub hasEdge).card := by
    rw [← Listing.card_ofHasFiniteCard hsize]
    refine listing_card_of_bijective _ _ vsub ?_ ?_
    · intro u w h
      exact Subtype.ext (congrArg (fun x => x.val.val) h)
    · intro u
      exact ⟨⟨u.val.val, u.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hors := arenaFlat_PartialFaceCount_listing_partition_card orbits hits
  have hsupp := arenaFlat_PartialFaceCount_listing_partition_card support hasEdge
  change _ + _ = supportCard n A at hsupp
  change _ + _ = (Listing.fin F).card at hors
  rw [arenaFlat_PartialFaceCount_listing_fin_card] at hors
  omega

/-- With no active edges, the partial face orbits are exactly the ambient
nonisolated-vertex rotation cycles. -/
theorem partial_empty_face_count {F : Nat} (hA : Adj n A)
    (rot : Dart n A → Dart n A) (ht : ∀ d, tail (rot d) = tail d)
    (ho : ∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)
    (fc : OrbitCode (partialStep hA.1 rot (fun _ _ => False)) F) :
    F = supportCard n A := by
  let j : Empty → Dart n A := Empty.elim
  have hj (d : Dart n A) : (∃ x, j x = d) ↔ False :=
    ⟨fun ⟨x, _⟩ => x.elim, False.elim⟩
  let ac : FiniteCode (fun x y : Empty =>
      ∃ k, iterateMap (partialStep hA.1 rot (fun _ _ => False)) k (j x) = j y) 0 :=
    ⟨Empty.elim, (fun i => Fin.elim0 i), fun x => x.elim⟩
  have hsize : HasFiniteCard {u : Vertex n // ∃ _w : Vertex n, False} 0 :=
    ⟨fun u => False.elim (u.property.elim (fun _ h => h)),
      fun u => u.property.elim (fun _ h => h.elim), fun i => Fin.elim0 i⟩
  simpa using partial_face_count hA rot ht ho (fun _ _ h => h.elim) j hj ac fc hsize

end Arena.P002Foundations
end Flattened_Arena_PartialFaceCount

-- Source: Arena.ComponentEndpointCount
section Flattened_Arena_ComponentEndpointCount
                           

/-!
# Component endpoint counting

The reachability quotient of a symmetric graph with a nonempty connected
endpoint support has one active class and one singleton class for every
vertex outside that support.
-/

namespace Arena.P002Foundations

open Arena.Spec

private theorem reachable_eq_of_no_edge
    {n : Nat} {E : Vertex n → Vertex n → Prop} {u v : Vertex n}
    (hu : ¬ ∃ x, E u x) (h : Reachable n E u v) : u = v := by
  induction h with
  | refl => rfl
  | step _ hedge ih =>
      rw [← ih] at hedge
      exact False.elim (hu ⟨_, hedge⟩)

private theorem has_edge_of_reachable_to_support
    {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, E u v → E v u) {u v : Vertex n}
    (h : Reachable n E u v) (hv : ∃ x, E v x) : ∃ x, E u x := by
  have h' := reachable_symm hsym h
  cases h' with
  | refl => exact hv
  | step _ hedge => exact ⟨_, hsym _ _ hedge⟩

private theorem arenaFlat_ComponentEndpointCount_listing_partition_card {α : Type} (l : Listing α)
    (P : α → Prop) [DecidablePred P] :
    (l.sub P).card + (l.sub (fun x => ¬ P x)).card = l.card := by
  rw [Listing.card_sub, Listing.card_sub]
  simpa [Listing.card, decide_not] using
    (List.filter_append_perm (fun x => decide (P x)) l.xs).length_eq

private theorem arenaFlat_ComponentEndpointCount_listing_fin_card (n : Nat) : (Listing.fin n).card = n := by
  simp [Listing.fin, Listing.card]

private theorem listing_other_fin_card {k : Nat} (q : Fin k) :
    ((Listing.fin k).sub (fun i => i ≠ q)).card + 1 = k := by
  let only : Listing {i : Fin k // i = q} :=
    ⟨[⟨q, rfl⟩], by simp, fun i => List.mem_singleton.mpr (Subtype.ext i.2)⟩
  have hone : ((Listing.fin k).sub (fun i => i = q)).card = 1 :=
    Listing.card_eq_of_same_type _ only
  have hpartition := arenaFlat_ComponentEndpointCount_listing_partition_card (Listing.fin k) (fun i => i = q)
  rw [arenaFlat_ComponentEndpointCount_listing_fin_card, hone] at hpartition
  exact (Nat.add_comm _ _).trans hpartition

/-- If all endpoints belong to one active component, the finite reachability
quotient counts that component once and every off-support vertex once. -/
theorem connected_support_component_count
    {n C V : Nat} {E : Vertex n → Vertex n → Prop}
    (cc : FiniteCode (Reachable n E) C)
    (hsize : HasFiniteCard {u : Vertex n // ∃ v, E u v} V)
    (hsym : ∀ u v, E u v → E v u)
    (hnonempty : ∃ u v, E u v)
    (hconn : ∀ u v, (∃ x, E u x) → (∃ y, E v y) → Reachable n E u v) :
    C + V = n + 1 := by
  classical
  obtain ⟨a, va, hva⟩ := hnonempty
  let p : Vertex n → Prop := fun u => ∃ v, E u v
  have ha : p a := ⟨va, hva⟩
  let q : Fin C := cc.code a
  have active_iff (u : Vertex n) : cc.code u = q ↔ p u := by
    constructor
    · intro h
      exact has_edge_of_reachable_to_support hsym ((cc.exact u a).mp h) ha
    · intro hu
      exact (cc.exact u a).mpr (hconn u a hu ha)
  let rep : Fin C → Vertex n := fun i => Classical.choose (cc.onto i)
  have rep_code (i : Fin C) : cc.code (rep i) = i := Classical.choose_spec (cc.onto i)
  let f : {i : Fin C // i ≠ q} → {u : Vertex n // ¬ p u} := fun i =>
    ⟨rep i.1, fun hu => i.2 ((rep_code i.1).symm.trans ((active_iff _).mpr hu))⟩
  let g : {u : Vertex n // ¬ p u} → {i : Fin C // i ≠ q} := fun u =>
    ⟨cc.code u.1, fun h => u.2 ((active_iff _).mp h)⟩
  have gf : ∀ i, g (f i) = i := fun i => Subtype.ext (rep_code i.1)
  have fg : ∀ u, f (g u) = u := by
    intro u
    have h : Reachable n E (rep (cc.code u.1)) u.1 :=
      (cc.exact _ _).mp (rep_code (cc.code u.1))
    exact Subtype.ext (reachable_eq_of_no_edge (f (g u)).2 h)
  have hoff := Listing.card_bij ((Listing.fin C).sub (fun i => i ≠ q))
    ((Listing.fin n).sub (fun u => ¬ p u)) f g gf fg
  have hactive : ((Listing.fin n).sub p).card = V :=
    hasFiniteCard_unique (Listing.card_toHasFiniteCard _) hsize
  have hvertices := arenaFlat_ComponentEndpointCount_listing_partition_card (Listing.fin n) p
  have hclasses := listing_other_fin_card q
  rw [arenaFlat_ComponentEndpointCount_listing_fin_card, hactive] at hvertices
  omega

/-- With no edges, every reachability class is a singleton. -/
theorem empty_component_count
    {n C : Nat}
    (cc : FiniteCode (Reachable n (fun _ _ => False)) C) : C = n := by
  let idCode : FiniteCode (fun u v : Vertex n => u = v) n :=
    ⟨id, fun u => ⟨u, rfl⟩, fun _ _ => Iff.rfl⟩
  apply finiteCode_card_eq cc idCode
  intro u v
  exact ⟨reachable_eq_of_no_edge (fun ⟨_, h⟩ => h), fun h => h ▸ Reachable.refl u⟩

end Arena.P002Foundations
end Flattened_Arena_ComponentEndpointCount

-- Source: Arena.InducedPlaneMap
section Flattened_Arena_InducedPlaneMap
                                
                           
                             
                                   

/-! A first-return rotation inherits the exact PlaneMap condition. For each
nonisolated induced root, activate only the edges of its component. This is an
intermediate state between no active edges and activation of its full ambient
component. Both extreme states have the same Euler defect; the possible
contribution of globally isolated vertices is the same constant at all three
states. -/

namespace Arena.P002Foundations

open Arena.Spec

private theorem reachability_code {n : Nat} {E : Vertex n → Vertex n → Prop}
    (hs : ∀ u v, E u v → E v u) : ∃ c, Nonempty (FiniteCode (Reachable n E) c) :=
  finiteCode_exists (Listing.fin n)
    ⟨Reachable.refl, reachable_symm hs, reachable_trans⟩

private theorem component_face_orbit_code {m : Nat} {B : Vertex m → Vertex m → Prop}
    (hs : ∀ u v, B u v → B v u) (q : Dart m B → Dart m B)
    (qi : Function.Injective q) (qt : ∀ d, tail (q d) = tail d) (r : Vertex m) :
    ∃ f, Nonempty (FiniteCode (fun x y : ComponentDart m B r =>
      ∃ k, iterateMap (FaceStep hs q) k x.val = y.val) f) := by
  obtain ⟨f, ⟨c⟩⟩ := orbitCode_exists (componentDartListing r)
    (componentFaceStep_injective hs q r qt (fun _ _ h => qi h))
  refine ⟨f, ⟨⟨c.code, c.onto, fun x y => (c.exactOrbit x y).trans ?_⟩⟩⟩
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (componentFaceStep_iterate_val hs q r qt k x).symm.trans
      (congrArg Subtype.val hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext ((componentFaceStep_iterate_val hs q r qt k x).trans hk)⟩

private theorem component_activation_defect {n m v k f F C : Nat}
    {A : Vertex n → Vertex n → Prop} {e : Vertex m → Vertex n} {r : Vertex m}
    (hA : Adj n A) (he : Function.Injective e)
    (p : Dart n A → Dart n A) (pt : ∀ d, tail (p d) = tail d)
    (pc : ∀ d d', tail d = tail d' → ∃ i, iterateMap p i d = d')
    (q : Dart m (inducedAdj e A) → Dart m (inducedAdj e A))
    (qt : ∀ d, tail (q d) = tail d) (hfr : FirstReturn p (inducedDart e A) q)
    (hr : ∃ u, inducedAdj e A r u)
    (hv : HasFiniteCard (ComponentVertices m (inducedAdj e A) r) v)
    (hk : HasFiniteCard (ComponentEdge m (inducedAdj e A) r) k)
    (faces : FiniteCode (fun x y : ComponentDart m (inducedAdj e A) r =>
      ∃ i, iterateMap (FaceStep (fun u v h => hA.1 (e u) (e v) h) q) i x.val = y.val) f)
    (activeFaces : OrbitCode (partialStep hA.1 p (componentActivation e A r)) F)
    (activeComponents : FiniteCode (Reachable n (componentActivation e A r)) C) :
    eulerDefect n F (activeEdgeCard n (componentActivation e A r)) C =
      (supportCard n A : Int) - (n : Int) + ((v : Int) + (f : Int) - (k : Int) - 2) := by
  let E := componentActivation e A r
  let j := componentActivationDart e A r
  have hsize := componentActivation_support_card he hA.1 hr hv
  let ac : FiniteCode (fun x y => ∃ i, iterateMap (partialStep hA.1 p E) i (j x) = j y) f :=
    ⟨faces.code, faces.onto, fun x y => (faces.exact x y).trans
      (componentActivation_orbit_iff he hA.1 hfr qt x y)⟩
  have hface := partial_face_count hA p pt pc componentActivation_sub j
    componentActivationDart_image ac activeFaces hsize
  have hcomp := connected_support_component_count activeComponents hsize
    (componentActivation_symm hA.1) (componentActivation_nonempty hr)
    (componentActivation_support_connected hA.1)
  have hedge : activeEdgeCard n E = k :=
    hasFiniteCard_unique (activeEdgeListing n E).card_toHasFiniteCard
      (componentActivation_edge_card he hA hk)
  unfold eulerDefect
  change (n : Int) + (F : Int) - (activeEdgeCard n E : Int) - 2 * (C : Int) = _
  rw [hedge]
  omega

/-- Restriction along any injective vertex map preserves the frozen
rotation, exact face-orbit code, and Euler equation, component by component. -/
theorem induced_planeMap {m n : Nat} {A : Vertex n → Vertex n → Prop}
    {e : Vertex m → Vertex n} (he : Function.Injective e) (hA : Adj n A)
    (hmap : PlaneMap n A hA.1) :
    PlaneMap m (inducedAdj e A) (fun u v h => hA.1 (e u) (e v) h) := by
  obtain ⟨p, pi', _, pt, pc, cert⟩ := hmap
  have pi : Function.Injective p := fun _ _ h => pi' _ _ h
  obtain ⟨q, hfr, qi, qs, qt, qc⟩ := induced_rotation_firstReturn he p pi pt pc
  let hs' : ∀ u v, inducedAdj e A u v → inducedAdj e A v u :=
    fun u v h => hA.1 (e u) (e v) h
  let empty : Vertex n → Vertex n → Prop := fun _ _ => False
  have se : ∀ u v, empty u v → empty v u := fun _ _ h => h
  obtain ⟨F₀, ⟨faces₀⟩⟩ := partialStep_code hA.1 pi se
  obtain ⟨C₀, ⟨comps₀⟩⟩ := reachability_code se
  have d₀ : eulerDefect n F₀ (activeEdgeCard n empty) C₀ =
      (supportCard n A : Int) - (n : Int) := by
    rw [partial_empty_face_count hA p pt pc faces₀, empty_component_count comps₀]
    change eulerDefect n (supportCard n A) (activeEdgeCard n (fun _ _ => False)) n = _
    rw [activeEdgeCard_empty]
    unfold eulerDefect
    omega
  have hfrId : FirstReturn p (inducedDart (id : Vertex n → Vertex n) A) p := by
    intro d
    exact ⟨1, ⟨by omega, rfl⟩, fun _ hk _ => hk⟩
  refine ⟨q, fun _ _ h => qi h, qs, qt, qc, ?_⟩
  intro r hr
  let E := componentActivation e A r
  let U := componentActivation id A (e r)
  have se' : ∀ u v, E u v → E v u := componentActivation_symm hA.1
  have su : ∀ u v, U u v → U v u := componentActivation_symm hA.1
  let v := (componentVertexListing r (A := inducedAdj e A)).card
  let k := (componentEdgeListing r (A := inducedAdj e A)).card
  have hv : HasFiniteCard (ComponentVertices m (inducedAdj e A) r) v :=
    componentVertex_hasFiniteCard r
  have hk : HasFiniteCard (ComponentEdge m (inducedAdj e A) r) k :=
    componentEdge_hasFiniteCard r
  obtain ⟨f, ⟨faces⟩⟩ := component_face_orbit_code hs' q qi qt r
  obtain ⟨F, ⟨facesE⟩⟩ := partialStep_code hA.1 pi se'
  obtain ⟨C, ⟨compsE⟩⟩ := reachability_code se'
  have dE := component_activation_defect hA he p pt pc q qt hfr hr hv hk faces facesE compsE
  have hrA : ∃ u, A (e r) u := by
    obtain ⟨x, hx⟩ := hr
    exact ⟨e x, hx⟩
  obtain ⟨vU, kU, fU, hvU, hkU, ⟨fcU, fsU, feU⟩, eulerU⟩ := cert (e r) hrA
  obtain ⟨FU, ⟨facesU⟩⟩ := partialStep_code hA.1 pi su
  obtain ⟨CU, ⟨compsU⟩⟩ := reachability_code su
  have dU := component_activation_defect hA (fun {_ _} h => h : Function.Injective (id : Vertex n → Vertex n))
    p pt pc p pt hfrId hrA hvU hkU ⟨fcU, fsU, feU⟩ facesU compsU
  have le₀E := partialStep_defect_le_of_subrelation hA p pi pt se se'
    (fun _ _ h => h.elim) componentActivation_sub faces₀ facesE comps₀ compsE
  have leEU := partialStep_defect_le_of_subrelation hA p pi pt se' su
    componentActivation_subset_ambient_component componentActivation_sub facesE facesU compsE compsU
  rw [dE, d₀] at le₀E
  rw [dU, dE] at leEU
  refine ⟨v, k, f, hv, hk, ⟨faces.code, faces.onto, faces.exact⟩, ?_⟩
  omega

end Arena.P002Foundations
end Flattened_Arena_InducedPlaneMap

-- Source: Arena.InducedRestriction
section Flattened_Arena_InducedRestriction
                                         

/-! Proofs of local induced-subgraph restriction facts. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- An induced pullback preserves adjacency, subcubicity, short-cycle
exclusions, and any already-given L(2,1)-labeling. No embedding or restriction
of a `PlaneMap` certificate is asserted here. -/
theorem induced_restriction {m n : Nat}
    (embed : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop)
    (hinj : Function.Injective embed)
    (hadj : Adj n A) (hsub : Subcubic n A) (hshort : NoShortCycles n A) :
    Adj m (inducedAdj embed A) ∧
      Subcubic m (inducedAdj embed A) ∧
      NoShortCycles m (inducedAdj embed A) ∧
      (L21Labeling n A → L21Labeling m (inducedAdj embed A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro u v huv
      exact hadj.1 (embed u) (embed v) huv
    · intro u huu
      exact hadj.2 (embed u) huu
  · intro v hfour
    rcases hfour with ⟨a, b, c, d, hab, hac, had', hbc, hbd, hcd, hva, hvb, hvc, hvd⟩
    apply hsub (embed v)
    refine ⟨embed a, embed b, embed c, embed d, ?_, ?_, ?_, ?_, ?_, ?_, hva, hvb, hvc, hvd⟩
    · intro heq
      exact hab (hinj heq)
    · intro heq
      exact hac (hinj heq)
    · intro heq
      exact had' (hinj heq)
    · intro heq
      exact hbc (hinj heq)
    · intro heq
      exact hbd (hinj heq)
    · intro heq
      exact hcd (hinj heq)
  · rcases hshort with ⟨h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c hab hbc hca hcycle
      apply h3 (embed a) (embed b) (embed c)
      · intro heq
        exact hab (hinj heq)
      · intro heq
        exact hbc (hinj heq)
      · intro heq
        exact hca (hinj heq)
      · exact hcycle
    · intro a b c d hab hac had' hbc hbd hcd hcycle
      apply h4 (embed a) (embed b) (embed c) (embed d)
      · intro heq
        exact hab (hinj heq)
      · intro heq
        exact hac (hinj heq)
      · intro heq
        exact had' (hinj heq)
      · intro heq
        exact hbc (hinj heq)
      · intro heq
        exact hbd (hinj heq)
      · intro heq
        exact hcd (hinj heq)
      · exact hcycle
    · intro a b c d e hab hac had' hae hbc hbd hbe hcd hce hde hcycle
      apply h5 (embed a) (embed b) (embed c) (embed d) (embed e)
      · intro heq
        exact hab (hinj heq)
      · intro heq
        exact hac (hinj heq)
      · intro heq
        exact had' (hinj heq)
      · intro heq
        exact hae (hinj heq)
      · intro heq
        exact hbc (hinj heq)
      · intro heq
        exact hbd (hinj heq)
      · intro heq
        exact hbe (hinj heq)
      · intro heq
        exact hcd (hinj heq)
      · intro heq
        exact hce (hinj heq)
      · intro heq
        exact hde (hinj heq)
      · exact hcycle
    · intro a b c d e f hab hac had' hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef hcycle
      apply h6 (embed a) (embed b) (embed c) (embed d) (embed e) (embed f)
      · intro heq
        exact hab (hinj heq)
      · intro heq
        exact hac (hinj heq)
      · intro heq
        exact had' (hinj heq)
      · intro heq
        exact hae (hinj heq)
      · intro heq
        exact haf (hinj heq)
      · intro heq
        exact hbc (hinj heq)
      · intro heq
        exact hbd (hinj heq)
      · intro heq
        exact hbe (hinj heq)
      · intro heq
        exact hbf (hinj heq)
      · intro heq
        exact hcd (hinj heq)
      · intro heq
        exact hce (hinj heq)
      · intro heq
        exact hcf (hinj heq)
      · intro heq
        exact hde (hinj heq)
      · intro heq
        exact hdf (hinj heq)
      · intro heq
        exact hef (hinj heq)
      · exact hcycle
  · intro hlabel
    obtain ⟨label, hedge, hpath⟩ := hlabel
    refine ⟨fun u => label (embed u), ?_, ?_⟩
    · intro u v huv
      exact hedge (embed u) (embed v) huv
    · intro u w v huw hwv huv
      apply hpath (embed u) (embed w) (embed v)
      · change A (embed u) (embed w) at huw
        exact huw
      · change A (embed w) (embed v) at hwv
        exact hwv
      · intro heq
        exact huv (hinj heq)

/-- The named induced-restriction milestone holds. -/
theorem induced_restriction_milestone {m n : Nat}
    (embed : Vertex m → Vertex n) (A : Vertex n → Vertex n → Prop) :
    induced_restriction_statement embed A := by
  intro hinj hadj hsub hshort
  exact induced_restriction embed A hinj hadj hsub hshort

end Arena.P002Foundations
end Flattened_Arena_InducedRestriction

-- Source: Arena.LowDegreeExtensionMilestones
section Flattened_Arena_LowDegreeExtensionMilestones
                         

/-!
# Local minimum-degree reduction milestone

`L21DeletedAt` explicitly states that every edge and every two-edge path in
the graph induced away from one vertex is labeled correctly. This module makes
no claim that a `PlaneMap` certificate survives vertex deletion.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- A labeling of the induced subgraph obtained by deleting `leaf`. -/
def L21DeletedAt {n : Nat} (A : Vertex n → Vertex n → Prop)
    (leaf : Vertex n) : Prop :=
  ∃ label : Vertex n → Fin 10,
    (∀ u v, u ≠ leaf → v ≠ leaf → A u v → L21Far (label u) (label v)) ∧
    (∀ u w v, u ≠ leaf → w ≠ leaf → v ≠ leaf →
      A u w → A w v → u ≠ v → label u ≠ label v)

/-- A vertex has at most one distinct neighbor (in fact, any two of its
neighbors are equal). -/
def AtMostOneNeighbor {n : Nat} (A : Vertex n → Vertex n → Prop)
    (leaf : Vertex n) : Prop :=
  ∀ u v, A leaf u → A leaf v → u = v

/-- Local milestone: a labeling after deleting a vertex of degree at most one
extends to a labeling of the original subcubic graph. -/
def low_degree_extension_statement {n : Nat}
    (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ _hadj : Adj n A, ∀ _hsub : Subcubic n A, ∀ leaf : Vertex n,
    AtMostOneNeighbor A leaf → L21DeletedAt A leaf → L21Labeling n A

end Arena.P002Foundations
end Flattened_Arena_LowDegreeExtensionMilestones

-- Source: Arena.LowDegreeExtension
section Flattened_Arena_LowDegreeExtension
                                         

/-! Proof of the local extension step for deleted degree-zero/one vertices. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- A labeling of the graph induced away from `leaf` extends over `leaf` when
`leaf` has at most one neighbor. The isolated case is handled by an arbitrary
label; the degree-one case uses the checked palette extension lemma. -/
theorem extend_at_most_one_neighbor {n : Nat}
    (A : Vertex n → Vertex n → Prop)
    (hadj : Adj n A) (hsub : Subcubic n A) (leaf : Vertex n)
    (hone : AtMostOneNeighbor A leaf) (hdel : L21DeletedAt A leaf) :
    L21Labeling n A := by
  obtain ⟨label, hedge, hpath⟩ := hdel
  by_cases hex : ∃ parent, A leaf parent
  · obtain ⟨parent, hparent⟩ := hex
    have hleaf : ∀ v, A leaf v → v = parent := by
      intro v hv
      exact hone v parent hv hparent
    have hparent' : A parent leaf := hadj.1 leaf parent hparent
    have hbase : L21Away n A leaf := by
      refine ⟨label, hedge, ?_⟩
      intro u w v hu hv huw hwv huv
      by_cases hw : w = leaf
      · subst w
        have hleft : A leaf u := hadj.1 u leaf huw
        have hright : A leaf v := hwv
        have heq : u = v := hone u v hleft hright
        exact (huv heq).elim
      · exact hpath u w v hu hw hv huw hwv huv
    obtain ⟨fullLabel, hedgeFull, hpathFull⟩ :=
      extend_leaf_labeling hadj hsub hadj.1 leaf parent hparent' hleaf hbase
    exact ⟨fullLabel, hedgeFull, hpathFull⟩
  · let fullLabel : Vertex n → Fin 10 := fun v => if v = leaf then 0 else label v
    have hisol : ∀ v, ¬ A leaf v := by
      intro v hv
      exact hex ⟨v, hv⟩
    refine ⟨fullLabel, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u = leaf
      · subst u
        exact False.elim (hisol v huv)
      · by_cases hv : v = leaf
        · subst v
          exact False.elim (hisol u (hadj.1 u leaf huv))
        · change L21Far (fullLabel u) (fullLabel v)
          simpa [fullLabel, hu, hv] using hedge u v hu hv huv
    · intro u w v huw hwv huv
      by_cases hu : u = leaf
      · subst u
        exact False.elim (hisol w huw)
      · by_cases hw : w = leaf
        · subst w
          exact False.elim (hisol u (hadj.1 u leaf huw))
        · by_cases hv : v = leaf
          · subst v
            exact False.elim (hisol w (hadj.1 w leaf hwv))
          · simpa [fullLabel, hu, hw, hv] using hpath u w v hu hw hv huw hwv huv

/-- The named local low-degree extension milestone. -/
theorem low_degree_extension_milestone {n : Nat}
    (A : Vertex n → Vertex n → Prop) : low_degree_extension_statement A := by
  intro hadj hsub leaf hone hdel
  exact extend_at_most_one_neighbor A hadj hsub leaf hone hdel

end Arena.P002Foundations
end Flattened_Arena_LowDegreeExtension

-- Source: Arena.MinimalDegreeMilestones
section Flattened_Arena_MinimalDegreeMilestones
                               

/-!
# Conditional minimal-counterexample degree reduction

If every one-vertex deletion is already labelable, a non-labelable subcubic
graph cannot contain a vertex with fewer than two neighbors. This is only the
local graph/labeling implication; it does not establish that deletion graphs
inherit a `PlaneMap` certificate.
-/

namespace Arena.P002Foundations

open Arena.Spec

/-- Every one-vertex deletion has an L(2,1)-labeling on its induced subgraph. -/
def EveryDeletionLabelable {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ leaf : Vertex n, L21DeletedAt A leaf

/-- Each vertex has two distinct neighbors. -/
def MinimumDegreeTwo {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ leaf : Vertex n, ∃ u v : Vertex n,
    A leaf u ∧ A leaf v ∧ u ≠ v

/-- Conditional reduction: a counterexample whose vertex deletions are all
labelable has minimum degree at least two. -/
def minimal_degree_two_statement {n : Nat} (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ _hadj : Adj n A, ∀ _hsub : Subcubic n A,
    EveryDeletionLabelable A → ¬ L21Labeling n A → MinimumDegreeTwo A

end Arena.P002Foundations
end Flattened_Arena_MinimalDegreeMilestones

-- Source: Arena.MinimalDegree
section Flattened_Arena_MinimalDegree
                                    

/-! A local conditional minimum-degree reduction from one-vertex extensions. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- If deleting any one vertex leaves a labelable induced graph, then an
unlabelable subcubic graph has no vertex of degree zero or one. -/
theorem minimal_degree_two_of_deletion_labelable {n : Nat}
    (A : Vertex n → Vertex n → Prop)
    (hadj : Adj n A) (hsub : Subcubic n A)
    (hdeletions : EveryDeletionLabelable A)
    (hnolabel : ¬ L21Labeling n A) : MinimumDegreeTwo A := by
  intro leaf
  classical
  apply Classical.byContradiction
  intro hnone
  have hone : AtMostOneNeighbor A leaf := by
    intro u v hlu hlv
    exact Classical.byContradiction (fun hne => hnone ⟨u, v, hlu, hlv, hne⟩)
  have hdel : L21DeletedAt A leaf := hdeletions leaf
  exact hnolabel (extend_at_most_one_neighbor A hadj hsub leaf hone hdel)

/-- Named milestone form of the conditional minimum-degree reduction. -/
theorem minimal_degree_two_milestone {n : Nat}
    (A : Vertex n → Vertex n → Prop) : minimal_degree_two_statement A := by
  intro hadj hsub hdeletions hnolabel
  exact minimal_degree_two_of_deletion_labelable A hadj hsub hdeletions hnolabel

end Arena.P002Foundations
end Flattened_Arena_MinimalDegree

-- Source: Arena.SmallerDeletions
section Flattened_Arena_SmallerDeletions
                                 
                                     
                            
                               
                       
                          

/-! Strong induction applies to every proper vertex deletion, not just to
deletions whose remaining graph is connected. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- The strong-induction premise for the frozen labeling implication. -/
def SmallerOrdersLabelable (n : Nat) : Prop :=
  ∀ m, m < n → ∀ B : Vertex m → Vertex m → Prop,
    (hB : Adj m B) → Subcubic m B → NoShortCycles m B → PlaneMap m B hB.1 → L21Labeling m B

/-- A proper vertex subset can be reindexed by a smaller initial interval. -/
theorem proper_vertex_subset_reindex {n : Nat} (P : Vertex n → Prop) (hproper : ∃ z, ¬ P z) :
    ∃ m, m < n ∧ ∃ e : Vertex m → Vertex n, Function.Injective e ∧
      ∀ u, P u ↔ ∃ i, e i = u := by
  classical
  obtain ⟨z, hz⟩ := hproper
  let s := (Listing.fin n).sub P
  obtain ⟨enc, dec, hleft, hright⟩ := listing_reindex s
  let e (i : Vertex s.card) : Vertex n := (dec i).val
  have he : Function.Injective e := by
    intro i j hij
    have hh := congrArg enc (show dec i = dec j from Subtype.ext hij)
    simpa only [hright] using hh
  let extended : Fin (s.card + 1) → Vertex n := Fin.cases z e
  have hextended : Function.Injective extended := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
      have h' : z = e j := by simpa [extended] using h
      exact (hz (h' ▸ (dec j).property)).elim
    · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · have h' : e i = z := by simpa [extended] using h
        exact (hz (h'.symm ▸ (dec i).property)).elim
      · have h' : e i = e j := by simpa [extended] using h
        exact congrArg Fin.succ (he h')
  have hle := fin_injective_le extended hextended
  refine ⟨s.card, by omega, e, he, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    exact ⟨enc ⟨u, hu⟩, congrArg Subtype.val (hleft ⟨u, hu⟩)⟩
  · rintro ⟨i, rfl⟩
    exact (dec i).property

/-- Transport the label on a reindexed deletion back to the surviving
vertices. The labels at deleted vertices are unconstrained. -/
theorem l21_outside_of_reindexed {m n : Nat} {A : Vertex n → Vertex n → Prop}
    {S : Vertex n → Prop} {e : Vertex m → Vertex n}
    (hrange : ∀ u, ¬ S u ↔ ∃ i, e i = u) (hlabel : L21Labeling m (inducedAdj e A)) :
    ∃ old, L21Outside A S old := by
  classical
  obtain ⟨lab, hEdge, hPath⟩ := hlabel
  let index (u : Vertex n) (hu : ¬ S u) : Vertex m :=
    Classical.choose ((hrange u).mp hu)
  have hindex (u : Vertex n) (hu : ¬ S u) : e (index u hu) = u :=
    Classical.choose_spec ((hrange u).mp hu)
  let old (u : Vertex n) : Fin 10 := if hu : ¬ S u then lab (index u hu) else 0
  have old_eq (u : Vertex n) (hu : ¬ S u) : old u = lab (index u hu) := by
    simp [old, hu]
  refine ⟨old, ?_, ?_⟩
  · intro u v hu hv huv
    rw [old_eq u hu, old_eq v hv, farTwo_iff_l21Far]
    apply hEdge
    change A (e (index u hu)) (e (index v hv))
    rwa [hindex u hu, hindex v hv]
  · intro u w v hu hw hv huw hwv huv
    rw [old_eq u hu, old_eq v hv]
    apply hPath (index u hu) (index w hw) (index v hv)
    · change A (e (index u hu)) (e (index w hw))
      rwa [hindex u hu, hindex w hw]
    · change A (e (index w hw)) (e (index v hv))
      rwa [hindex w hw, hindex v hv]
    · intro heq
      exact huv ((hindex u hu).symm.trans ((congrArg e heq).trans (hindex v hv)))

/-- With C.1a and C.1b available, every proper deletion is labelable under
the strong-induction premise, regardless of its component structure. -/
theorem proper_deletions_of_smaller_orders {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hA : Adj n A) (hsub : Subcubic n A) (hshort : NoShortCycles n A)
    (hmap : PlaneMap n A hA.1) (hsmaller : SmallerOrdersLabelable n) :
    AllProperDeletionsLabelable A := by
  classical
  intro S hS
  obtain ⟨m, hm, e, he, hrange⟩ := proper_vertex_subset_reindex (fun u => ¬ S u) (by simpa using hS)
  obtain ⟨hB, hBsub, hBshort, _⟩ := induced_restriction e A he hA hsub hshort
  exact l21_outside_of_reindexed hrange
    (hsmaller m hm (inducedAdj e A) hB hBsub hBshort (induced_planeMap he hA hmap))

theorem single_deletion_labelable_of_proper {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hdel : AllProperDeletionsLabelable A) : EveryDeletionLabelable A := by
  intro r
  obtain ⟨old, hedge, hpath⟩ := hdel (fun u => u = r) ⟨r, rfl⟩
  exact ⟨old, fun u v hu hv h => (farTwo_iff_l21Far _ _).mp (hedge u v hu hv h), hpath⟩

theorem minimum_degree_two_of_proper_deletions {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hA : Adj n A) (hsub : Subcubic n A) (hdel : AllProperDeletionsLabelable A)
    (hnot : ¬ L21Labeling n A) : MinimumDegreeTwo A :=
  minimal_degree_two_of_deletion_labelable A hA hsub (single_deletion_labelable_of_proper hdel) hnot

theorem component_min_degree_two_of_minimum {n : Nat} {A : Vertex n → Vertex n → Prop}
    {r : Vertex n} (hmin : MinimumDegreeTwo A) : component_min_degree_two (A := A) (root := r) := by
  intro v
  obtain ⟨a, b, ha, hb, hne⟩ := hmin v.val
  let pair : List {u : Vertex n // A v.val u} := [⟨a, ha⟩, ⟨b, hb⟩]
  have hnd : pair.Nodup := by
    have hs : (⟨a, ha⟩ : {u : Vertex n // A v.val u}) ≠ ⟨b, hb⟩ :=
      fun h => hne (congrArg Subtype.val h)
    simp [pair, hs]
  have hle := hnd.length_le_of_subset (l₂ := (componentNeighborListing v).xs)
    (fun x _ => (componentNeighborListing v).all x)
  exact hle

end Arena.P002Foundations
end Flattened_Arena_SmallerDeletions

-- Source: Arena.TargetReduction
section Flattened_Arena_TargetReduction
                              
                          
                               
                                
                       
                             

/-! Assemble the graph argument, taking the finite seven-cycle palette theorem
as an explicit hypothesis. The unconditional frozen target is a separate
declaration using the verified palette certificate. -/

namespace Arena.P002Foundations

open Arena.Spec

/-- Reduce the exact frozen target to the seven-cycle finite-list lemma. -/
theorem target_of_seven_list_extension (extension : SevenListExtensionStatement) : Target := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hA hsub hshort hmap
    by_cases hsmall : n ≤ 5
    · exact small_order_l21 A hA hsmall
    have hdel := proper_deletions_of_smaller_orders hA hsub hshort hmap ih
    apply Classical.byContradiction
    intro hnot
    have hmin := minimum_degree_two_of_proper_deletions hA hsub hdel hnot
    have hadjTwo := no_adjacent_degree_two hA hsub hdel hnot
    have hpathTwo := no_two_path_degree_two hA hsub hshort hdel hnot
    by_cases hdisc : ∃ u v, ¬ Reachable n A u v
    · exact hnot (l21_of_disconnected_proper_deletions hA.1 hdel hdisc)
    let root : Vertex n := ⟨0, by omega⟩
    have hroot : ∃ v, A root v := by
      obtain ⟨a, _, ha, _, _⟩ := hmin root
      exact ⟨a, ha⟩
    have hminC := component_min_degree_two_of_minimum (r := root) hmin
    obtain ⟨rot, hrotInj, _, hrotTail, hrotCycle, hcomponents⟩ := hmap
    obtain ⟨_, _, _, hvertices, hedges, ⟨faceCode, hcover, hcode⟩, heuler⟩ :=
      hcomponents root hroot
    obtain ⟨d, e, hp, hde, hsame, hd, he⟩ := exceptional_seven_face_exists
      hA hsub hshort rot hrotTail hrotInj hrotCycle hminC hadjTwo hpathTwo
      hvertices hedges faceCode hcover hcode heuler
    obtain ⟨v, vi, vcyc, vz, vw⟩ := face_seven_cycle_degree_two
      hA rot hrotTail hrotInj hrotCycle hshort hminC hadjTwo hpathTwo d e hp hde hsame hd he
    exact hnot (seven_configuration_with_palette extension hA hsub hshort hdel v vi vcyc vz vw)

end Arena.P002Foundations
end Flattened_Arena_TargetReduction

-- Source: Arena.Proof
section Flattened_Arena_Proof
                 
                            
                               

namespace Arena.Proof

/-- Proof of the frozen P002 specification, with no unproved list hypothesis. -/
theorem main_solution : Arena.Spec.Target :=
  Arena.P002Foundations.target_of_seven_list_extension
    (fun P => Arena.P002Foundations.palette_seven_cycle (P := P))

end Arena.Proof
end Flattened_Arena_Proof
