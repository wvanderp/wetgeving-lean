import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Wet op de economische delicten, titel VII–IX: de berechting

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 38, 39 en 45 (eerste aanleg), 46–49
(rechtsgeding) en 52–55 (hoger beroep).
-/

namespace Wetgeving.WetEconomischeDelicten

/-! ## Titel VII: de rechter in eerste aanleg -/

/-- Welke rechtbank oordeelt. -/
@[artikel "38"]
inductive Rechtbank where
  | rechtbankAmsterdam
  /-- De rechtbank die volgens de gewone regels bevoegd is. -/
  | gewoneRechtbank
  deriving DecidableEq, Repr

/-- Art. 38: economische delicten gaan bij uitsluiting naar de rechtbank. Bij de Verordening marktmisbruik is
dat altijd de rechtbank Amsterdam (lid 2). -/
@[artikel "38"]
def art38_rechtbank (v : Voorschrift) : Rechtbank :=
  if v.wet = .verordening596_2014 then .rechtbankAmsterdam else .gewoneRechtbank

/-- De kamer die een zaak behandelt. -/
inductive Kamer where
  | economisch | andere
  deriving DecidableEq, Repr

/-- De feiten die samen ten laste zijn gelegd. -/
structure Tenlastelegging where
  economischeDelicten : Nat
  /-- Andere strafbare feiten waarvoor deze rechtbank bevoegd is. -/
  andereFeiten : Nat
  /-- De feiten zijn in samenhang begaan. -/
  samenhang : Bool
  deriving DecidableEq, Repr

/-- Art. 38 lid 1 en 39: welke kamer de zaak kan behandelen. Zuiver economische zaken gaan naar de economische
kamer; bij samenhang met andere feiten kan zowel de economische (lid 1) als een andere kamer (lid 2). -/
@[artikel "38" 1, artikel "39"]
def art39_kamerBevoegd (t : Tenlastelegging) : Kamer → Bool
  | .economisch => decide (0 < t.economischeDelicten) && (t.andereFeiten == 0 || t.samenhang)
  | .andere => decide (0 < t.andereFeiten) && (t.economischeDelicten == 0 || t.samenhang)

vereist WetOpDeRechterlijkeOrganisatie art "52" voor art39_kamerBevoegd
  omdat "de economische kamers van de rechtbank"

/-- Zijn economische en andere feiten zonder samenhang ten laste gelegd, dan kan geen kamer alles behandelen. -/
theorem art39_zonderSamenhang (e a : Nat) (he : 0 < e) (ha : 0 < a) (k : Kamer) :
    art39_kamerBevoegd ⟨e, a, false⟩ k = false := by
  have h1 : a ≠ 0 := by omega
  have h2 : e ≠ 0 := by omega
  cases k <;> simp [art39_kamerBevoegd, h1, h2]

/-- Art. 45: de kinderrechter houdt zijn bevoegdheden, "behoudens het bepaalde in artikel 38": dat de rechtbank
bij uitsluiting oordeelt en marktmisbruik naar Amsterdam gaat. `kinderrechterBevoegd` volgt uit andere wetten. -/
@[artikel "45"]
def art45_kinderrechter (v : Voorschrift) (kinderrechterBevoegd inAmsterdam : Bool) : Bool :=
  kinderrechterBevoegd && (art38_rechtbank v == .gewoneRechtbank || inAmsterdam)

/-! ## Titel VIII: het geding in eerste aanleg -/

/-- Art. 46 en 53 lid 2: de raadkamer behandelt economische zaken in het openbaar, in eerste aanleg en in hoger
beroep. -/
@[artikel "46", artikel "53" 2]
def raadkamerOpenbaar : Bool := true

/-- De aanduiding van het feit in de dagvaarding. -/
structure Dagvaarding where
  feit : Bool
  /-- "omstreeks welke tijd" -/
  tijd : Bool
  /-- "waar ter plaatse" -/
  plaats : Bool
  /-- Voldoet ook aan art. 261 Wetboek van Strafvordering. -/
  volledig : Bool
  deriving DecidableEq, Repr

/-- Art. 47: een korte aanduiding van feit, tijd en plaats is genoeg. -/
@[artikel "47"]
def art47_voldoet (d : Dagvaarding) : Bool := d.volledig || (d.feit && d.tijd && d.plaats)

vereist WetboekVanStrafvordering art "261" voor art47_voldoet
  omdat "de volledige tenlastelegging waarvan art. 47 afwijkt"

/-- Art. 48 lid 1 onder 1° en lid 2: na een korte aanduiding mag de officier op de zitting het feit nader
opgeven. Hij moet dat als de verdachte anders in zijn verdediging benadeeld zou worden. Dit geldt bij de
politierechter en bij de meervoudige kamer. -/
@[artikel "48"]
inductive Art48_NadereOpgave where
  | nietAanDeOrde | toegestaan | verplicht
  deriving DecidableEq, Repr

@[artikel "48"]
def art48_nadereOpgave (d : Dagvaarding) (verdedigingBenadeeld : Bool) : Art48_NadereOpgave :=
  if d.volledig then .nietAanDeOrde else if verdedigingBenadeeld then .verplicht else .toegestaan

vereist WetboekVanStrafvordering art "376" lid 1 voor art48_nadereOpgave
  omdat "lid 1 onder 1° wijkt hiervan af"
vereist WetboekVanStrafvordering art "367" voor art48_nadereOpgave
  omdat "lid 1: art. 367 tot en met 381 van overeenkomstige toepassing"
vereist WetboekVanStrafvordering art "398" voor art48_nadereOpgave
  omdat "lid 1: art. 398 onder 2° van overeenkomstige toepassing"

/-- Art. 48 lid 1 onder 2°: het onderzoek wordt ook geschorst als de officier uitstel vraagt voor de nadere
opgave. `andereGrond`: een grond uit het Wetboek van Strafvordering. -/
@[artikel "48" 1]
def art48_schorsing (uitstelVoorNadereOpgave andereGrond : Bool) : Bool :=
  uitstelVoorNadereOpgave || andereGrond

/-- Hoe een verzoek aan de rechter wordt gedaan. -/
inductive Verzoekwijze where
  | opPapier
  /-- `aangewezen`: met een voorziening die bij of krachtens AMvB is aangewezen. -/
  | elektronisch (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 49 en 55: verzoeken van de verdachte, zijn erfgenamen of de veroordeelde kunnen elektronisch, ook in
hoger beroep. -/
@[artikel "49", artikel "55"]
def art49_verzoekwijze : Verzoekwijze → Bool
  | .opPapier => true
  | .elektronisch aangewezen => aangewezen

/-! ## Titel IX: hoger beroep -/

/-- Art. 52: de economische kamer van het hof oordeelt uitsluitend over vonnissen van een economische kamer van
de rechtbank. -/
@[artikel "52"]
def art52_economischeKamerHof (vonnisVan : Kamer) : Bool := vonnisVan == .economisch

vereist WetOpDeRechterlijkeOrganisatie art "64" voor art52_economischeKamerHof
  omdat "de economische kamers van de gerechtshoven"

/-- Een economisch delict dat volgens art. 39 lid 2 door een andere kamer is berecht, gaat in hoger beroep dus
niet naar de economische kamer van het hof. -/
theorem art39_52_andereKamer (t : Tenlastelegging) (_ : art39_kamerBevoegd t .andere = true) :
    art52_economischeKamerHof .andere = false := rfl

/-- Art. 53 lid 1: bij economische delicten is de raadkamer een economische kamer. -/
@[artikel "53" 1]
def art53_lid1_raadkamer (economischDelict : Bool) : Kamer := if economischDelict then .economisch else .andere

/-- Art. 54: de economische kamers van het hof kunnen ook buiten de zetel van het hof zitting houden. -/
@[artikel "54"]
def art54_zittingToegestaan (_inZetelVanHetHof : Bool) : Bool := true

/-- Handel met voorwetenschap (art. 14 Verordening marktmisbruik) gaat naar Amsterdam. -/
example : art38_rechtbank { wet := .verordening596_2014, artikel := nr!"14" } = .rechtbankAmsterdam ∧
    art38_rechtbank { wet := .winkeltijdenwet, artikel := nr!"2" } = .gewoneRechtbank := by decide

end Wetgeving.WetEconomischeDelicten
