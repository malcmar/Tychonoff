/-
Copyright (c) 2026 M. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: M
-/

import Mathlib.Tactic

/-! # Definiciones y lemas auxiliares de teoría básica de conjuntos. -/

/-! ## Definiciones de imagen y preimagen. -/

/-
def preimagen {A B : Type*} (f : A -> B) (S : Set B) : Set A := Set.ofPred (fun x => ((f x) ∈ S))
def imagen {A B : Type*} (f : A -> B) (S : Set A) : Set B :=
    Set.ofPred (fun y => ∃ (x : A), x ∈ S ∧ f x = y)

#check Set.ofPred -- Set A no es definicionalmente igual a A → Prop ?
-/

def preimagen {A B : Type*} (f : A → B) (S : Set B) : Set A := {a | f a ∈ S}
def imagen {A B : Type*} (f : A → B) (S : Set A) : Set B := {b | ∃ (a : A), a ∈ S ∧ f a = b}

/-! ## Lemas básicos. -/

lemma inter_contenido {X : Type*} {A B C D : Set X} (h1 : A ⊆ B) (h2 : C ⊆ D) : A ∩ C ⊆ B ∩ D := by
  intro x hx
  obtain ⟨hxA,hxB⟩ := hx
  constructor
  · exact h1 hxA
  · exact h2 hxB

-- Este es un lema auxiliar. La preimagen de la unión es igual a la unión de las preimágenes.
lemma union_pre {A B : Type*} (f : A -> B) (F : Set (Set B)) :
  preimagen f (⋃₀F) = ⋃₀{preimagen f S | S ∈ F} := by
  ext a
  constructor <;> intro h
  · unfold preimagen at h
    obtain ⟨B1,hB1⟩ := h
    use preimagen f B1
    constructor
    · use B1
      constructor
      · exact hB1.left
      · rfl
    · unfold preimagen
      exact hB1.right
  · unfold preimagen
    rw [Set.mem_ofPred]
    obtain ⟨A1,hA1⟩ := h
    obtain ⟨hA1₁,hA1₂⟩ := hA1
    rw [Set.mem_ofPred] at hA1₁
    obtain ⟨S,hS⟩ := hA1₁
    use S
    constructor
    · exact hS.left
    · rw [← hS.right] at hA1₂
      unfold preimagen at hA1₂
      rw [Set.mem_ofPred] at hA1₂
      exact hA1₂


def sobreyectiva {X Y : Type*} (f : X → Y) : Prop := ∀ (y : Y), ∃ (x : X), f x = y

def continua {X Y : Type*} [espX : TopologicalSpace X] [espY : TopologicalSpace Y] (f : X → Y)
  : Prop := ∀ (G : Set Y), espY.IsOpen G → espX.IsOpen (preimagen f G)

#check (continua)
#check (@continua)
