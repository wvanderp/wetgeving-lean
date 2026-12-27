import Basis.Verwijzing

/-!
# Basis: verwijzingen in de wettekst die niet kloppen

Soms wijst een wet naar een lid dat is opgeschoven of een artikel dat is vervallen. Leg dan vast wat er staat én wat is
bedoeld, zodat `lake exe wetgeving verwijzingen` alle gevallen vindt en `tools/actualiteit.py` meldt als een van de
bepalingen verandert.

* `@[verkeerdeVerwijzing in "6.3" lid 9, staat "6.3" lid 2, bedoeld "6.3" lid 3 en "6.3" lid 4]` bij de stelling die laat
  zien dat de verwijzing niet klopt.
* `verkeerdeVerwijzing in "30a" lid 3, staat "57", bedoeld onbekend, omdat "art. 57 is vervallen"` als er (nog) geen
  stelling over is.

Een bepaling van een andere regeling krijgt haar sleutel ervoor: `staat Kieswet "E 13" lid 1`. Een onderdeel heet
`onder "b"`. `bedoeld onbekend`: niet te zeggen; `bedoeld geen`: de verwijzing kan weg. Klopt zij nu nog en pas straks
niet meer, zet dan `vanaf "2027-01-01"` achter het bedoelde.
-/

open Lean Elab Command

namespace Wetgeving

/-- Een bepaling waarnaar een tekst verwijst. Zonder `regeling` is het de regeling waarin de verwijzing staat. -/
structure Verwijsdoel where
  regeling : Option String := none
  artikel : String
  lid : Option Nat := none
  onder : Option String := none
  deriving Inhabited, BEq, Hashable, Repr

/-- Wat de wetgever volgens ons bedoelde. -/
inductive Bedoeling where
  | onbekend
  /-- De verwijzing had moeten verdwijnen. -/
  | geen
  | doelen (ds : Array Verwijsdoel)
  deriving Inhabited, BEq, Repr

/-- Een verwijzing die niet klopt. -/
structure VerkeerdeVerwijzing where
  /-- De module waarin dit is vastgelegd; daaruit volgt de regeling. -/
  module : Name
  /-- De stelling die het laat zien. -/
  stelling : Option Name
  plaats : Verwijsdoel
  staat : Array Verwijsdoel
  bedoeld : Bedoeling
  /-- De eerste dag waarop de verwijzing niet meer klopt, als die nog moet komen. -/
  vanaf : Option String
  /-- Waarom, als er geen stelling is. -/
  reden : String
  deriving Inhabited

initialize verkeerdeVerwijzingExt : SimplePersistentEnvExtension VerkeerdeVerwijzing (Array VerkeerdeVerwijzing) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xs => xs.foldl (· ++ ·) #[] }

/-- `Kieswet "E 13" lid 1 onder "b"`. -/
syntax verwijsdoel := (ident ppSpace)? str (&" lid " num)? (&" onder " str)?
syntax verwijsdoelen := verwijsdoel (&" en " verwijsdoel)*
syntax bedoeling := &"onbekend" <|> &"geen" <|> verwijsdoelen
syntax verwijsfout := "in " verwijsdoel ", " &"staat " verwijsdoelen ", " &"bedoeld " bedoeling (&" vanaf " str)?

private def leesDoel : TSyntax ``verwijsdoel → AttrM Verwijsdoel
  | `(verwijsdoel| $[$r:ident]? $a:str $[lid $l:num]? $[onder $o:str]?) => do
    if a.getString.trimAscii.isEmpty then throwErrorAt a "leeg artikelnummer"
    return ⟨r.map (·.getId.toString), a.getString, l.map (·.getNat), o.map (·.getString)⟩
  | _ => throwUnsupportedSyntax

private def leesDoelen : TSyntax ``verwijsdoelen → AttrM (Array Verwijsdoel)
  | `(verwijsdoelen| $d:verwijsdoel $[en $ds:verwijsdoel]*) => (#[d] ++ ds).mapM leesDoel
  | _ => throwUnsupportedSyntax

private def isDatum (s : String) : Bool :=
  s.length == 10 && ((s.splitOn "-").map (·.length)) == [4, 2, 2] && s.all fun c => c.isDigit || c == '-'

private def leesFout (stelling : Option Name) (reden : String) : TSyntax ``verwijsfout → AttrM VerkeerdeVerwijzing
  | `(verwijsfout| in $p:verwijsdoel, staat $ss:verwijsdoelen, bedoeld $b:bedoeling $[vanaf $v:str]?) => do
    let plaats ← leesDoel p
    if plaats.regeling.isSome then throwErrorAt p "de verwijzing staat altijd in de regeling van dit bestand; laat de sleutel weg"
    let staat ← leesDoelen ss
    let bedoeld : Bedoeling ← match b with
      | `(bedoeling| onbekend) => pure .onbekend
      | `(bedoeling| geen) => pure .geen
      | `(bedoeling| $ds:verwijsdoelen) => pure (.doelen (← leesDoelen ds))
      | _ => throwUnsupportedSyntax
    if bedoeld == .doelen staat then throwErrorAt b "wat er staat en wat is bedoeld, is hetzelfde"
    if let some v := v then unless isDatum v.getString do throwErrorAt v "schrijf de datum als 2027-01-01"
    return ⟨(← getEnv).mainModule, stelling, plaats, staat, bedoeld, v.map (·.getString), reden⟩
  | _ => throwUnsupportedSyntax

/-- Bij een stelling: zij laat zien dat deze verwijzing niet klopt. -/
syntax (name := verkeerdeVerwijzingAttr) &"verkeerdeVerwijzing " verwijsfout : attr

initialize registerBuiltinAttribute {
  name := `verkeerdeVerwijzingAttr
  descr := "de stelling laat zien dat een verwijzing in de wettekst niet klopt"
  add := fun decl stx _ => match stx with
    | `(attr| verkeerdeVerwijzing $f:verwijsfout) => do
      unless wasOriginallyTheorem (← getEnv) decl do
        throwError "`verkeerdeVerwijzing` hoort bij een stelling; gebruik zonder stelling het commando met `omdat`"
      let v ← leesFout (some decl) "" f
      modifyEnv (verkeerdeVerwijzingExt.addEntry · v)
    | _ => throwUnsupportedSyntax }

/-- Zonder stelling: `verkeerdeVerwijzing in "30a" lid 3, staat "57", bedoeld onbekend, omdat "…"`. -/
syntax (name := verkeerdeVerwijzingCmd) "verkeerdeVerwijzing " verwijsfout ", " &"omdat " str : command

elab_rules : command
  | `(verkeerdeVerwijzing $f:verwijsfout, omdat $o:str) => do
    if o.getString.trimAscii.isEmpty then throwErrorAt o "geef een reden"
    let v ← liftCoreM <| leesFout none o.getString f
    modifyEnv (verkeerdeVerwijzingExt.addEntry · v)

end Wetgeving
