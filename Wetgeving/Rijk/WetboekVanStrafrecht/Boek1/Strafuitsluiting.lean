import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straftoemeting
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Toezegging

/-!
# Wetboek van Strafrecht, Boek 1, titel III en IIIa: uitsluiting, verhoging en vermindering van straf (art. 39–44a)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 39–43: wie niet strafbaar is -/

/-- Een aanval waartegen iemand zich verdedigt (art. 41). -/
@[artikel "41" 1]
structure Aanranding where
  ogenblikkelijk : Bool
  wederrechtelijk : Bool
  /-- Gericht tegen eigen of andermans lijf, eerbaarheid of goed. -/
  tegenLijfEerbaarheidOfGoed : Bool
  /-- Verdediging was noodzakelijk. -/
  verdedigingNoodzakelijk : Bool
  /-- De wijze van verdedigen was geboden. -/
  geboden : Bool
  /-- Lid 2: de overschrijding was het onmiddellijke gevolg van een hevige gemoedsbeweging door de aanranding. -/
  hevigeGemoedsbeweging : Bool := false
  deriving DecidableEq, Repr

/-- Was er een noodweersituatie: een aanranding waartegen verdediging nodig was? -/
@[artikel "41" 1]
def Aanranding.noodweersituatie (a : Aanranding) : Bool :=
  a.ogenblikkelijk && a.wederrechtelijk && a.tegenLijfEerbaarheidOfGoed && a.verdedigingNoodzakelijk

/-- Art. 41 lid 1: noodweer. -/
@[artikel "41" 1]
def Aanranding.noodweer (a : Aanranding) : Bool := a.noodweersituatie && a.geboden

/-- Art. 41 lid 2: noodweerexces: de grenzen zijn overschreden, door een hevige gemoedsbeweging. -/
@[artikel "41" 2]
def Aanranding.noodweerexces (a : Aanranding) : Bool := a.noodweersituatie && !a.geboden && a.hevigeGemoedsbeweging

/-- Zonder noodweersituatie is er ook geen noodweerexces, hoe hevig de emotie ook was. -/
theorem Aanranding.excesVraagtNoodweersituatie (a : Aanranding) (h : a.noodweersituatie = false) :
    a.noodweer = false ∧ a.noodweerexces = false := by simp [Aanranding.noodweer, Aanranding.noodweerexces, h]

/-- Gronden waarop een feit of dader niet strafbaar is (art. 39–43). -/
inductive Strafuitsluiting where
  /-- Art. 39: niet toe te rekenen wegens een psychische stoornis, psychogeriatrische aandoening of verstandelijke
  handicap. -/
  | ontoerekenbaar (stoornis nietToeTeRekenen : Bool)
  /-- Art. 40: door overmacht gedrongen. -/
  | overmacht (gedrongen : Bool)
  /-- Art. 41. -/
  | verdediging (a : Aanranding)
  /-- Art. 42 lid 1: ter uitvoering van een wettelijk voorschrift. -/
  | wettelijkVoorschrift (terUitvoering : Bool)
  /-- Art. 42 lid 2 en 3: geweld door een ambtenaar, ook van een vreemde staat. -/
  | ambtelijkGeweld (rechtmatigeUitoefening volgensGeweldsinstructie : Bool)
  /-- Art. 43 lid 1: een bevoegd gegeven ambtelijk bevel. -/
  | bevoegdBevel (terUitvoering : Bool)
  /-- Art. 43 lid 2: een onbevoegd gegeven bevel, te goeder trouw als bevoegd gezien, binnen de ondergeschiktheid. -/
  | onbevoegdBevel (teGoederTrouw binnenOndergeschiktheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 39–43: slaagt het beroep? -/
@[artikel "39", artikel "40", artikel "41", artikel "42" 1, artikel "42" 2, artikel "42" 3, artikel "43" 1, artikel "43" 2]
def Strafuitsluiting.slaagt : Strafuitsluiting → Bool
  | .ontoerekenbaar s n => s && n
  | .overmacht g => g
  | .verdediging a => a.noodweer || a.noodweerexces
  | .wettelijkVoorschrift t => t
  | .ambtelijkGeweld r i => r && i
  | .bevoegdBevel t => t
  | .onbevoegdBevel g b => g && b

/-- Ambtelijk geweld buiten de geweldsinstructie valt niet onder art. 42 lid 2. Een ander beroep, zoals noodweer, blijft
mogelijk. -/
example : (Strafuitsluiting.ambtelijkGeweld true false).slaagt = false ∧
    (Strafuitsluiting.verdediging ⟨true, true, true, true, true, false⟩).slaagt = true := by decide

/-! ## Art. 43a–44bis: strafverhoging -/

/-- Verhoog alle vrijheidsstraffen met een derde, met de grenzen van art. 10 lid 4 en 18 lid 3. -/
@[artikel "10" 3, artikel "18" 2]
def Strafbedreiging.vrijheidsstrafDerdeHoger (s : Strafbedreiging) (grond : LangerDan25) : Strafbedreiging :=
  { s.pasGevangenisstrafAan (fun d => min (metDerde d) (art10_maximum (some grond))) with
    hechtenis := s.hechtenis.map fun h => .dagen (min (metDerde h.inDagen) (maand (art18_maximumMaanden true))) }

/-- Art. 43b: de groepen soortgelijke misdrijven binnen het wetboek (1°–3°). -/
@[artikel "43b"]
def art43b_groepen : List Opsomming :=
  [srs!"105, 174, 208 t/m 210, 213, 214, 216 t/m 222bis, 225 t/m 232, 310, 311, 312, 315, 317, 318, 321 t/m 323a, 326 t/m 332, 341, 343, 344, 359, 361, 366, 373, 402, 416, 417, 420bis, 420bis.1, 420ter",
   srs!"92, 108, 109, 110, 115, 116, 117 t/m 117b, 141, 181, 182, 287 t/m 291, 293, 296, 300 t/m 303, 381, 382, 395, 396",
   srs!"261 t/m 271, 418, 419"]

/-- Een misdrijf voor de vergelijking van art. 43b. -/
inductive Misdrijfplaats where
  | sr (artikel : Artikelnr)
  /-- 4° -/ | opiumwet
  /-- 5° -/ | wetWapensEnMunitie
  /-- 6° -/ | wegenverkeerswet
  | elders
  deriving DecidableEq, Repr

/-- Art. 43b: zijn twee misdrijven "in elk geval" soortgelijk? Van art. 293 telt alleen lid 1 en van art. 373 alleen het
laatste lid; dat onderscheid zit niet in het artikelnummer. Buiten de lijst kan de rechter misdrijven toch soortgelijk
vinden (`rechterVindtSoortgelijk`). -/
@[artikel "43b"]
def soortgelijk (a b : Misdrijfplaats) (rechterVindtSoortgelijk : Bool := false) : Bool :=
  rechterVindtSoortgelijk || match a, b with
    | .sr x, .sr y => art43b_groepen.any fun g => g.bevat x && g.bevat y
    | .elders, _ => false
    | a, b => a == b

/-- **Schuldheling en schuldwitwassen worden verschillend behandeld.** Art. 43b noemt eenvoudig witwassen (420bis.1) wel,
maar schuldheling (417bis) en schuldwitwassen (420quater) niet. Tussen heling en schuldheling geldt de lijst dus niet. -/
theorem art43b_schuldheling :
    soortgelijk (.sr sr!"416") (.sr sr!"420bis") = true ∧ soortgelijk (.sr sr!"416") (.sr sr!"417bis") = false ∧
    soortgelijk (.sr sr!"420bis") (.sr sr!"420quater") = false := by decide

/-- **Tussen art. 43b en de zeden- en vrijheidsdelicten is geen verband.** Verkrachting (243) en gijzeling (282a) staan in geen
enkele groep; ook twee keer hetzelfde misdrijf is daar alleen soortgelijk als de rechter dat vindt. -/
theorem art43b_zedenOntbreken :
    ([sr!"243", sr!"250", sr!"273f", sr!"282", sr!"282a", sr!"285"].all fun a => !soortgelijk (.sr a) (.sr a)) = true := by
  decide

/-- Art. 43a: recidive. De vroegere veroordeling was tot gevangenisstraf wegens een soortgelijk misdrijf, en is tijdens het
plegen nog geen vijf jaar onherroepelijk. Tijd in detentie verlengt de termijn. -/
@[artikel "43a"]
def art43a_recidive (soortgelijkMisdrijf totGevangenisstraf : Bool) (dagenSindsOnherroepelijk dagenVrijheidBenomen : Nat) :
    Bool :=
  soortgelijkMisdrijf && totGevangenisstraf && decide (dagenSindsOnherroepelijk < jaar 5 + dagenVrijheidBenomen)

/-- Art. 43a: de straf bij recidive: gevangenisstraf en hechtenis een derde hoger, met dertig jaar als grens. De geldboete
stijgt niet. -/
@[artikel "43a"]
def art43a_straf (s : Strafbedreiging) (recidive : Bool) : Strafbedreiging :=
  if recidive then s.vrijheidsstrafDerdeHoger .herhaling else s

/-- Art. 44: een ambtenaar, ook van een vreemde staat, die een bijzondere ambtsplicht schendt of macht, gelegenheid of middel
uit zijn ambt gebruikt: alles behalve de geldboete een derde hoger. -/
@[artikel "44" 1, artikel "44" 2]
def art44_straf (s : Strafbedreiging) (ambtenaar plichtOfMiddelGebruikt : Bool) : Strafbedreiging :=
  if ambtenaar && plichtOfMiddelGebruikt then s.vrijheidsstrafDerdeHoger .ambtsplicht else s

/-- **Verhogen kan ook bij overtredingen een verschil maken, maar bij alleen geldboete nooit.** -/
theorem art44_alleenBoete (c : Boetecategorie) (a p : Bool) : art44_straf (alleenBoete c) a p = alleenBoete c := by
  cases a <;> cases p <;> rfl

/-- Vijftien jaar wordt twintig; vierentwintig jaar wordt niet tweeëndertig maar dertig. Een jaar hechtenis wordt een jaar en
vier maanden. -/
example : (art43a_straf (gevangenisOfBoete (jaar 15) .vijfde) true).gevangenisstraf = some (.tijdelijk (jaar 20)) ∧
    (art43a_straf (gevangenisOfBoete (jaar 24) .vijfde) true).gevangenisstraf = some (.tijdelijk (jaar 30)) ∧
    (art43a_straf (hechtenisOfBoete (.maanden 12) .derde) true).hechtenis = some (.dagen (maand 16)) := by decide

/-- Art. 44bis: een strafbaar feit met een discriminatoir oogmerk (art. 90quater lid 2), of met gedragingen erbij die haat of discriminatie
uitdrukken: tijdelijke gevangenisstraf of hechtenis een derde hoger. Art. 10 lid 3 en 18 lid 2 noemen dit artikel niet; vijfentwintig jaar
gevangenisstraf en een jaar hechtenis blijven daarom de grens. -/
@[artikel "44bis"]
def art44bis_straf (s : Strafbedreiging) (g : Option Discriminatiegrond) (oogmerk gedragingDruktHaatUit : Bool) : Strafbedreiging :=
  if art90quater_lid2_oogmerk g oogmerk || (g.isSome && gedragingDruktHaatUit) then
    { s.derdeHoger with hechtenis := s.hechtenis.map fun h => .dagen (min (metDerde h.inDagen) (max h.inDagen (maand (art18_maximumMaanden false)))) }
  else s

/-- **Discriminatie verhoogt een jaar hechtenis niet, misbruik van ambt wel.** Art. 18 lid 2 is niet aangevuld toen art. 44bis er op 1 juli 2025
bij kwam. Hetzelfde geldt voor gevangenisstraf boven vijfentwintig jaar (art. 10 lid 3). -/
theorem art44bis_grens (g : Discriminatiegrond) :
    (art44bis_straf (hechtenisOfBoete (.maanden 12) .derde) (some g) true false).hechtenis = some (.dagen (maand 12)) ∧
    (art44_straf (hechtenisOfBoete (.maanden 12) .derde) true true).hechtenis = some (.dagen (maand 16)) := by cases g <;> decide

/-- **Een mishandeling uit homohaat: vier jaar in plaats van drie.** Dan staat er ook lang genoeg op voor voorlopige hechtenis zonder dat art. 67
Wetboek van Strafvordering het artikel hoeft te noemen. Een motief buiten de vijf gronden, zoals haat tegen daklozen, telt niet. -/
theorem art44bis_mishandeling :
    (art44bis_straf (gevangenisOfBoete (jaar 3) .vierde) (some .seksueleGerichtheid) true false).jarenOfMeer 4 = true ∧
    art44bis_straf (gevangenisOfBoete (jaar 3) .vierde) none true true = gevangenisOfBoete (jaar 3) .vierde := by decide

/-! ## Art. 44a: strafvermindering voor een getuige -/

/-- Art. 44a lid 2: hoe de straf kan worden verminderd na een afspraak met een getuige. -/
@[artikel "44a" 2]
inductive Getuigenkorting where
  /-- a: zoveel dagen, uren of euro's eraf. -/
  | vermindering (eraf : Nat)
  /-- b: een deel van het onvoorwaardelijke deel wordt voorwaardelijk. -/
  | voorwaardelijk (deel : Nat)
  /-- c: een deel van de vrijheidsstraf wordt een taakstraf of geldboete. -/
  | vervanging (deel : Nat)
  deriving DecidableEq, Repr

/-- Art. 44a lid 1–3: blijft de korting binnen de grenzen? Onder a en b hoogstens de helft, onder c hoogstens een derde. Lid 3:
bij b geldt de grens van art. 14a niet, dus kan ook een straf boven vier jaar een voorwaardelijk deel krijgen. De afspraak bestaat pas als de
rechter-commissaris haar rechtmatig vindt (art. 226h lid 3 Wetboek van Strafvordering). -/
@[artikel "44a" 1, artikel "44a" 2, artikel "44a" 3]
def Getuigenkorting.toegestaan (straf : Nat) (vorderingOvJ rechtmatigGeoordeeld : Bool) : Getuigenkorting → Bool
  | .vermindering n | .voorwaardelijk n =>
    vorderingOvJ && WetboekVanStrafvordering.art226h_lid3_totStand rechtmatigGeoordeeld && decide (2 * n ≤ straf)
  | .vervanging n => vorderingOvJ && WetboekVanStrafvordering.art226h_lid3_totStand rechtmatigGeoordeeld && decide (3 * n ≤ straf)

/-- Een getuige kan bij twaalf jaar zes jaar voorwaardelijk krijgen, terwijl art. 14a daar niets voorwaardelijk toelaat. -/
theorem Getuigenkorting.buitenArt14a :
    (Getuigenkorting.voorwaardelijk (jaar 6)).toegestaan (jaar 12) true true = true ∧
    art14a_voorwaardelijk (.gevangenisstraf (jaar 12)) = .nietMogelijk := by decide

end Wetgeving.WetboekVanStrafrecht
