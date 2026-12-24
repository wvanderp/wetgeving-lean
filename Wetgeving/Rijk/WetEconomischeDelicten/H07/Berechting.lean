import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Kantonrechter
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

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

/-- Welke kamers van art. 6–71 Wet op de rechterlijke organisatie economische kamers zijn: die van art. 52 (rechtbank) en 64 (gerechtshof), enkelvoudig en
meervoudig. -/
@[artikel "38" 1, artikel "39", artikel "52"]
def Kamer.van : WetOpDeRechterlijkeOrganisatie.Kamer → Kamer
  | .economisch _ _ => .economisch
  | _ => .andere

/-- Een zuiver economische zaak kan dus niet naar de gewone politierechter; die van art. 52 doet haar. -/
example : art39_kamerBevoegd ⟨1, 0, false⟩ (Kamer.van .politierechter) = false ∧
    art39_kamerBevoegd ⟨1, 0, false⟩ (Kamer.van (.economisch .rechtbank false)) = true := by decide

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

/-- De opgave van het feit in de dagvaarding (art. 261 Wetboek van Strafvordering). -/
abbrev Dagvaarding := WetboekVanStrafvordering.Tenlastelegging

/-- Art. 47: een korte aanduiding van feit ("welk feit"), tijd ("omstreeks") en plaats is genoeg. -/
@[artikel "47"]
def art47_voldoet (d : Dagvaarding) : Bool := d.opgaveFeit && d.tijd && d.plaats

/-- **De economische dagvaarding mag de wet weglaten.** Wat aan art. 261 voldoet, voldoet ook aan art. 47; omgekeerd niet: de wettelijke
voorschriften en de omstandigheden mogen ontbreken. -/
theorem art47_korter (d : Dagvaarding) (h : d.volledig = true) :
    art47_voldoet d = true ∧ ∃ k : Dagvaarding, art47_voldoet k = true ∧ k.volledig = false := by
  refine ⟨?_, ⟨true, true, true, false, false⟩, by decide, by decide⟩
  simp only [WetboekVanStrafvordering.Tenlastelegging.volledig, Bool.and_eq_true] at h
  simp [art47_voldoet, h]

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

/-- Art. 48 lid 1: gaat het onderzoek in orde verder? Een verplichte nadere opgave moet zijn gedaan zoals art. 376 lid 1 Wetboek van
Strafvordering eist, maar anders dan daar is zij niet altijd verplicht. -/
@[artikel "48" 1]
def art48_opgaveInOrde (d nader : Dagvaarding) (verdedigingBenadeeld mondelingEnSchriftelijk : Bool) : Bool :=
  art48_nadereOpgave d verdedigingBenadeeld != .verplicht || WetboekVanStrafvordering.art376_nadereOpgave nader true mondelingEnSchriftelijk

/-- **Bij de gewone politierechter moet na een korte aanduiding altijd een nadere opgave volgen, in economische zaken niet.** -/
theorem art48_soepeler (d nader : Dagvaarding) :
    art48_opgaveInOrde d nader false false = true ∧ WetboekVanStrafvordering.art376_nadereOpgave nader true false = false := by
  constructor
  · unfold art48_opgaveInOrde art48_nadereOpgave; cases d.volledig <;> rfl
  · rfl

/-- Art. 48 lid 1: titel VII van Boek 2 van het Wetboek van Strafvordering (art. 367–381) geldt ook hier, zowel bij de politierechter als bij de
meervoudige kamer, behalve waar deze wet afwijkt. -/
@[artikel "48" 1]
def art48_titelVIIGeldt (wetWijktAf : Bool) : Bool := WetboekVanStrafvordering.art367_geldt wetWijktAf

/-- Art. 48 lid 1: bij een overtreding kan de verdachte zich laten vertegenwoordigen (art. 398 onder 2° Wetboek van Strafvordering). -/
@[artikel "48" 1]
def art48_vertegenwoordiging (misdrijf bevelInPersoon advocaatGevolmachtigd schriftelijkGemachtigd : Bool) : Bool :=
  WetboekVanStrafvordering.art398_vertegenwoordiging misdrijf bevelInPersoon advocaatGevolmachtigd schriftelijkGemachtigd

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

/-- **De twee wetten sluiten op elkaar aan**: een zaak van een kamer van de rechtbank komt volgens art. 64 Wet op de rechterlijke organisatie bij een economische
kamer van het hof precies als art. 52 dat zegt. -/
theorem art52_overeen (k h : WetOpDeRechterlijkeOrganisatie.Kamer) (m : Bool) (hh : k.beroepskamer m = some h) :
    Kamer.van h = .economisch ↔ art52_economischeKamerHof (Kamer.van k) = true := by
  cases k <;> simp only [WetOpDeRechterlijkeOrganisatie.Kamer.beroepskamer, Option.some.injEq, reduceCtorEq] at hh
  case economisch g b => cases g <;> simp at hh; subst hh; simp [Kamer.van, art52_economischeKamerHof]
  case douane g b => cases g <;> simp at hh; subst hh; simp [Kamer.van, art52_economischeKamerHof]
  all_goals subst hh; simp [Kamer.van, art52_economischeKamerHof]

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
