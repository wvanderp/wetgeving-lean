import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Goederenrecht

/-!
# Burgerlijk Wetboek Boek 10, titel 10, afdeling 3 tot en met 5: vorderingen, aandelen en effecten (art. 10:134 t/m 10:141)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Gekozen lezingen:
- Art. 10:138 lid 2: de vennootschap wijst een van de twee rechten aan (dat van de beurs of dat van de leveringsplaats); lid 3 stelt de eisen aan
  die aanwijzing. Voldoet zij niet, dan geldt lid 1.
- Art. 10:140: afdeling 4 wijkt voor art. 10:141 "voor zover" die afwijkt: waar art. 10:141 iets zegt, gaat het voor.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:134: is een vordering belichaamd in een stuk, dan beslist het recht van de plaats van het stuk of zij op naam of aan toonder is. -/
@[artikel "10:134"]
def art10_134_recht (stukLigging : Staat) : Staat := stukLigging

/-- De vraag over een vordering of aandeel op naam waarvoor art. 10:135 een recht aanwijst. -/
inductive Vorderingsvraag where
  /-- Lid 1: vatbaarheid voor overdracht of vestiging. -/
  | overdraagbaarheid
  /-- Lid 2: vereisten, gerechtigdheid, rechten, ontstaan en tenietgaan. -/
  | goederenrechtelijk
  /-- Lid 3: de verhouding tot de schuldenaar, tegenwerpen en bevrijdende betaling. -/
  | schuldenaar
  deriving DecidableEq, Repr

/-- Art. 10:135: de vatbaarheid en de verhouding tot de schuldenaar volgen het recht van de vordering; het goederenrecht overigens dat van de
overeenkomst die tot overdracht of vestiging verplicht. -/
@[artikel "10:135" 1, artikel "10:135" 2, artikel "10:135" 3]
def art10_135_recht (vordering overeenkomst : Staat) : Vorderingsvraag → Staat
  | .goederenrechtelijk => overeenkomst
  | _ => vordering

/-- **Twee rechten naast elkaar:** de cessie volgt de overeenkomst, de schuldenaar het recht van zijn schuld. -/
theorem art10_135_twee : art10_135_recht "V" "O" .overdraagbaarheid = "V" ∧ art10_135_recht "V" "O" .goederenrechtelijk = "O" ∧
    art10_135_recht "V" "O" .schuldenaar = "V" := by decide

/-- Art. 10:136 lid 1 en 2: bij een vordering aan toonder volgt het goederenrecht de plaats van het stuk, voor dezelfde onderwerpen als art. 10:135
lid 1 en 2; de schuldenaar volgt het recht van de vordering. -/
@[artikel "10:136" 1, artikel "10:136" 2]
def art10_136_recht (vordering stuk : Staat) (v : Vorderingsvraag) : Staat :=
  if v = .schuldenaar then vordering else stuk

/-- Anders dan op naam telt bij toonder ook voor de vatbaarheid de plaats van het stuk. -/
theorem art10_136_stuk : art10_136_recht "V" "S" .overdraagbaarheid = "S" ∧ art10_136_recht "V" "S" .goederenrechtelijk = "S" ∧
    art10_136_recht "V" "S" .schuldenaar = "V" ∧ art10_135_recht "V" "S" .overdraagbaarheid = "V" := by decide

/-- Art. 10:136 lid 3: art. 10:130 en 10:131 gelden overeenkomstig voor toondervorderingen. -/
@[artikel "10:136" 3]
def art10_136_lid3_uitoefenbaar (verkregen onverenigbaar : Bool) : Bool := art10_130_uitoefenbaar verkregen onverenigbaar

@[artikel "10:136" 3]
def art10_136_lid3_beschermd (stukBijVerkrijging : Staat) (o : Overdracht) (v : Verkrijgerspositie) (vreemd : Bool) : Bool :=
  art10_131_beschermd stukBijVerkrijging o v vreemd

/-- **Het recht op het stuk blijft bij verplaatsing,** en de bescherming volgt waar het stuk bij verkrijging was. -/
theorem art10_136_lid3 (o : Overdracht) (v : Verkrijgerspositie) (a : Bool) :
    art10_136_lid3_uitoefenbaar true true = false ∧ art10_136_lid3_beschermd nederland o v a = o.beschermd86 v := by
  simp [art10_136_lid3_uitoefenbaar, art10_136_lid3_beschermd, art10_130_uitoefenbaar, art10_131_beschermd]

/-- Art. 10:137: of een aandeelbewijs een aandeel op naam of aan toonder is, beslist het recht van de plaats van het bewijs, als het volgens het
recht van de vennootschap (`aandeelbewijsVolgensVennootschapsrecht`) een aandeelbewijs is. -/
@[artikel "10:137"]
def art10_137_recht (aandeelbewijsVolgensVennootschapsrecht : Bool) (ligging : Staat) : Option Staat :=
  if aandeelbewijsVolgensVennootschapsrecht then some (art10_134_recht ligging) else none

theorem art10_137 : art10_137_recht true "L" = some "L" ∧ art10_137_recht false "L" = none := by decide

/-- De aanwijzing van een ander recht door een Nederlandse nv met een notering aan een buitenlandse beurs (art. 10:138 lid 2 en 3). -/
structure Beursaanwijzing where
  nederlandseNv : Bool
  /-- Aan de aandelen is een op de beurs gebruikelijke vorm gegeven. -/
  beursvorm : Bool
  beursStaat : Staat
  /-- De staat waar met instemming van de beurs geleverd kan of moet worden. -/
  leveringsStaat : Staat
  aangewezen : Staat
  uitdrukkelijk : Bool
  kenbaar : Bool
  /-- Het aantal landelijk verspreide Nederlandse dagbladen waarin de aanwijzing is bekendgemaakt. -/
  dagbladen : Nat
  deriving DecidableEq, Repr

/-- Art. 10:138 lid 2 en 3: de aanwijzing geldt. -/
@[artikel "10:138" 2, artikel "10:138" 3]
def Beursaanwijzing.geldt (a : Beursaanwijzing) : Bool :=
  a.nederlandseNv && a.beursvorm && (a.aangewezen == a.beursStaat || a.aangewezen == a.leveringsStaat) && a.uitdrukkelijk && a.kenbaar &&
    decide (2 ≤ a.dagbladen)

/-- Art. 10:138 lid 1, 2 en 4: het goederenrechtelijke regime van een aandeel op naam volgt het recht van de vennootschap, of het aangewezen recht;
de verhouding tot de vennootschap (`tegenVennootschap`) volgt altijd het recht van de vennootschap. -/
@[artikel "10:138" 1, artikel "10:138" 4]
def art10_138_recht (vennootschap : Staat) (aanwijzing : Option Beursaanwijzing) (tegenVennootschap : Bool) : Staat :=
  if tegenVennootschap then vennootschap
  else match aanwijzing with
    | some a => if a.geldt then a.aangewezen else vennootschap
    | none => vennootschap

/-- **Een aanwijzing raakt nooit de verhouding tot de vennootschap,** en zonder twee dagbladen of bij een derde recht geldt zij niet. -/
theorem art10_138_aanwijzing :
    let a : Beursaanwijzing := ⟨true, true, "US", "BE", "US", true, true, 2⟩
    art10_138_recht nederland (some a) false = "US" ∧ art10_138_recht nederland (some a) true = nederland ∧
    art10_138_recht nederland (some { a with dagbladen := 1 }) false = nederland ∧
    art10_138_recht nederland (some { a with aangewezen := "F" }) false = nederland ∧
    art10_138_recht nederland (some { a with aangewezen := "BE" }) false = "BE" ∧
    art10_138_recht nederland (some { a with nederlandseNv := false }) false = nederland ∧
    art10_138_recht nederland (some { a with kenbaar := false }) false = nederland ∧
    art10_138_recht nederland (some { a with uitdrukkelijk := false }) false = nederland ∧
    art10_138_recht nederland (some { a with beursvorm := false }) false = nederland := by decide

/-- Art. 10:139 lid 1 en 2: bij een aandeel aan toonder volgt het goederenrecht de plaats van het stuk, de verhouding tot de vennootschap haar recht. -/
@[artikel "10:139" 1, artikel "10:139" 2]
def art10_139_recht (vennootschap stuk : Staat) (tegenVennootschap : Bool) : Staat := if tegenVennootschap then vennootschap else stuk

theorem art10_139 : art10_139_recht "V" "S" false = "S" ∧ art10_139_recht "V" "S" true = "V" := by decide

/-- Art. 10:139 lid 3: art. 10:130 en 10:131 gelden overeenkomstig. -/
@[artikel "10:139" 3]
def art10_139_lid3_beschermd (stukBijVerkrijging : Staat) (o : Overdracht) (v : Verkrijgerspositie) (vreemd : Bool) : Bool :=
  art10_131_beschermd stukBijVerkrijging o v vreemd

theorem art10_139_lid3 (o : Overdracht) (v : Verkrijgerspositie) (a : Bool) : art10_139_lid3_beschermd nederland o v a = o.beschermd86 v := by
  simp [art10_139_lid3_beschermd, art10_131_beschermd]

/-- Art. 10:141 lid 1 en 2: giraal overdraagbare effecten volgen het recht van de staat waar de rekening wordt gehouden. -/
@[artikel "10:141" 1, artikel "10:141" 2]
def art10_141_recht (rekeningStaat : Staat) : Staat := rekeningStaat

/-- Art. 10:140: hoort een aandeel bij een girale verzameling, dan wijkt afdeling 4 voor art. 10:141, voor zover die afwijkt. `afdeling4`: het
recht volgens art. 10:138 of 10:139; `rekening`: de staat van de rekening, `none` als het aandeel niet giraal is; `regeltOnderwerp`: art. 10:141
lid 2 gaat over dit onderwerp. -/
@[artikel "10:140"]
def art10_140_recht (afdeling4 : Staat) (rekening : Option Staat) (regeltOnderwerp : Bool) : Staat :=
  match rekening with
  | some r => if regeltOnderwerp then art10_141_recht r else afdeling4
  | none => afdeling4

/-- **Een giraal aandeel in een Nederlandse nv volgt de rekening,** niet het vennootschapsrecht, behalve waar art. 10:141 zwijgt. -/
theorem art10_140_giraal : art10_140_recht nederland (some "L") true = "L" ∧ art10_140_recht nederland (some "L") false = nederland ∧
    art10_140_recht nederland none true = nederland := by decide

end Wetgeving.BurgerlijkWetboek
