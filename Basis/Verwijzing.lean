import Lean

/-!
# Basis: artikelen en afhankelijkheden

Twee manieren om vast te leggen hoe regelingen samenhangen:

* `@[artikel "3" 1]` bij een declaratie: zij formaliseert art. 3 lid 1 van de regeling waarin het
  bestand staat. Het lid is optioneel; meer artikelen kan ook: `@[artikel "2", artikel "3"]`.
* `vereist Alcoholwet art "3" lid 1 voor art2_34c_kanBeperken omdat "vergunningplicht"`: de
  genoemde declaratie heeft een bepaling uit een andere regeling nodig. Die hoeft nog niet in Lean
  te staan en wordt niet geïmporteerd. Schrijf dit dus op vóórdat je de regel formaliseert.

De sleutel (`Alcoholwet`) is de mapnaam van de regeling. `lake exe wetgeving` leest beide terug en
bepaalt per `vereist` de status:

* **open**: het artikel staat nog niet in Lean;
* **beschikbaar**: het artikel staat in Lean, maar de declaratie gebruikt het nog niet;
* **gekoppeld**: de declaratie rekent met het artikel.

Verwijzingen die Lean zelf al ziet (een declaratie gebruikt een constante uit een andere regeling)
hoeven niet te worden opgeschreven.
-/

open Lean Elab Command

namespace Wetgeving

/-- Een bepaling: artikelnummer zoals in de officiële tekst, en eventueel het lid. -/
structure Vindplaats where
  artikel : String
  lid : Option Nat := none
  deriving Inhabited, BEq, Hashable, Repr

/-- `decl` formaliseert `plaats` van de regeling waarin zij staat. -/
structure Artikeltag where
  decl : Name
  plaats : Vindplaats
  deriving Inhabited

/-- `door` heeft `plaats` van `regeling` nodig. Zonder artikel gaat het om de hele regeling. -/
structure Vereiste where
  door : Name
  regeling : String
  plaats : Option Vindplaats
  reden : String
  deriving Inhabited

/-- Alles wat een module aan de kaart toevoegt. -/
inductive Kaartregel where
  | artikel (t : Artikeltag)
  | vereist (v : Vereiste)
  deriving Inhabited

initialize kaartExt : SimplePersistentEnvExtension Kaartregel (Array Kaartregel) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xs => xs.foldl (· ++ ·) #[] }

/-- `@[artikel "3" 1]`: deze declaratie formaliseert art. 3 lid 1. -/
syntax (name := artikelAttr) &"artikel" str (num)? : attr

initialize registerBuiltinAttribute {
  name := `artikelAttr
  descr := "formaliseert een artikel van de regeling waarin het bestand staat"
  add := fun decl stx _ => match stx with
    | `(attr| artikel $a:str $[$l:num]?) => do
      if a.getString.trimAscii.isEmpty then throwErrorAt a "leeg artikelnummer"
      modifyEnv (kaartExt.addEntry · (.artikel ⟨decl, a.getString, l.map (·.getNat)⟩))
    | _ => throwUnsupportedSyntax }

/-- `@[overweging "3.10.2"]`: deze declaratie legt rechtsoverweging 3.10.2 vast van de uitspraak
waarin het bestand staat. Op de kaart telt een overweging als een artikel. -/
syntax (name := overwegingAttr) &"overweging" str : attr

initialize registerBuiltinAttribute {
  name := `overwegingAttr
  descr := "legt een rechtsoverweging vast van de uitspraak waarin het bestand staat"
  add := fun decl stx _ => match stx with
    | `(attr| overweging $a:str) => do
      if a.getString.trimAscii.isEmpty then throwErrorAt a "leeg overwegingsnummer"
      modifyEnv (kaartExt.addEntry · (.artikel ⟨decl, a.getString, none⟩))
    | _ => throwUnsupportedSyntax }

/-- `vereist Alcoholwet art "3" lid 1 voor decl omdat "…"`: `decl` heeft deze bepaling nodig. -/
syntax (name := vereistCmd)
  "vereist " ident (&" art " str (&" lid " num)?)? &" voor " ident &" omdat " str : command

elab_rules : command
  | `(vereist $r:ident $[art $a:str $[lid $l:num]?]? voor $d:ident omdat $o:str) => do
    if o.getString.trimAscii.isEmpty then throwErrorAt o "geef een reden"
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
    let plaats := a.map fun s => (⟨s.getString, l.join.map (·.getNat)⟩ : Vindplaats)
    modifyEnv (kaartExt.addEntry · (.vereist ⟨n, r.getId.toString, plaats, o.getString⟩))

end Wetgeving
