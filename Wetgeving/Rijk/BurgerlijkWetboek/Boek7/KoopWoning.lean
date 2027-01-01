import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevolgenOvereenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Deeltijdgebruik

/-!
# Burgerlijk Wetboek Boek 7, titel 1: koop van een woning of een ander registergoed (art. 7:2, 7:3, 7:8 en 7:26 lid 3–6)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. De drie dagen bedenktijd volgen de Algemene termijnenwet; de termijnen van zes maanden zijn daarvoor te lang (art. 4 van die wet).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De koop van een woning (art. 7:2) -/

/-- De koop van een woning, voor zover art. 7:2, 7:8 en 7:26 ernaar vragen. -/
@[artikel "7:2" 1, artikel "7:2" 3, artikel "7:2" 5]
structure Woningkoop where
  koper : Partij := ⟨true, false⟩
  /-- Lid 1: een tot bewoning bestemde onroerende zaak of een bestanddeel daarvan. -/
  woning : Bool := true
  /-- Lid 3: deelnemings- of lidmaatschapsrechten die recht geven op het gebruik van een woning, zoals bij een flatcoöperatie. -/
  lidmaatschapsrecht : Bool := false
  /-- Lid 5. -/
  huurkoop : Bool := false
  /-- Lid 5: een openbare veiling ten overstaan van een notaris. -/
  notarieleVeiling : Bool := false
  /-- Lid 5: de overeenkomst voldoet ook aan een omschrijving van titel 1A. -/
  deeltijd : Option Deeltijdsoort := none
  deriving DecidableEq, Repr

namespace Woningkoop

/-- Art. 7:2 lid 1, 3 en 5: geldt de bescherming van art. 7:2? Alleen voor een consument, en niet bij huurkoop, een notariële veiling, een timeshare of een uitwisselingsovereenkomst. -/
@[artikel "7:2" 1, artikel "7:2" 3, artikel "7:2" 5]
def beschermd (k : Woningkoop) : Bool :=
  k.koper.consument && (k.woning || k.lidmaatschapsrecht) && !k.huurkoop && !k.notarieleVeiling && !(k.deeltijd == some .gebruikInDeeltijd || k.deeltijd == some .uitwisseling)

/-- Art. 7:2 lid 1 met art. 3:39: het gevolg als de koop niet schriftelijk is aangegaan. De wet geeft geen ander gevolg, dus nietigheid; of ook de verkoper zich daarop kan beroepen, is een vraag voor de rechter. -/
@[artikel "7:2" 1]
def geldigheid (k : Woningkoop) (schriftelijk : Bool) : Geldigheid := ({ zijdigheid := .meerzijdig, registergoed := true, gebreken := if k.beschermd && !schriftelijk then [.vorm none] else [] } : Rechtshandeling).geldigheid

end Woningkoop

/-- **Een mondelinge koop van een huis bindt een particulier niet, een belegger wel.** Ook wie een flatrecht koopt is beschermd; op de veiling en bij een timeshare gelden andere regels. Een vakantieproduct sluit art. 7:2 niet uit. -/
theorem art7_2_mondeling : ({} : Woningkoop).geldigheid false = .nietig ∧ ({} : Woningkoop).geldigheid true = .geldig ∧ ({ koper := ⟨true, true⟩ } : Woningkoop).geldigheid false = .geldig ∧ ({ koper := ⟨false, false⟩ } : Woningkoop).geldigheid false = .geldig ∧
    ({ woning := false, lidmaatschapsrecht := true } : Woningkoop).beschermd = true ∧ ({ woning := false } : Woningkoop).beschermd = false ∧ ({ notarieleVeiling := true } : Woningkoop).beschermd = false ∧ ({ huurkoop := true } : Woningkoop).beschermd = false ∧
    ({ deeltijd := some .gebruikInDeeltijd } : Woningkoop).beschermd = false ∧ ({ deeltijd := some .uitwisseling } : Woningkoop).beschermd = false ∧ ({ deeltijd := some .vakantieproduct } : Woningkoop).beschermd = true := by decide

/-- Art. 7:2 lid 2, eerste zin: moet de akte of een afschrift nu aan de koper ter hand worden gesteld? Wil de verkoper een gedateerd ontvangstbewijs ("desverlangd"), dan geeft hij haar "tegen afgifte" daarvan. -/
@[artikel "7:2" 2]
def Woningkoop.moetAkteGeven (k : Woningkoop) (bewijsVerlangd bewijsAangeboden : Bool) : Bool := k.beschermd && (!bewijsVerlangd || bewijsAangeboden)

/-- Wat voor de bedenktijd telt (art. 7:2 lid 2). -/
@[artikel "7:2" 2]
structure Woningbedenktijd where
  koop : Woningkoop := {}
  gesloten : Dag
  /-- De dag waarop de akte of een afschrift aan de koper ter hand is gesteld; `none`: nog niet. -/
  terHandGesteld : Option Dag
  /-- De dag waarop de koper een eerdere koop van dezelfde zaak van dezelfde verkoper met dit recht ontbond. -/
  eerderOntbonden : Option Dag := none
  deriving DecidableEq, Repr

namespace Woningbedenktijd

/-- Art. 7:2 lid 2, derde zin: komt binnen zes maanden na de ontbinding weer een koop tot stand, dan ontstaat het recht niet opnieuw. -/
@[artikel "7:2" 2]
def heeftRecht (b : Woningbedenktijd) : Bool := b.koop.beschermd && !b.eerderOntbonden.any fun d => decide (b.gesloten ≤ maandenLater d 6)

/-- Art. 7:2 lid 2: de laatste dag van de bedenktijd: drie dagen na de terhandstelling, met ten minste twee werkdagen (art. 1 en 2 Algemene termijnenwet). `none`: de termijn loopt nog niet. -/
@[artikel "7:2" 2]
def laatsteDag (b : Woningbedenktijd) : Option Dag := b.terHandGesteld.bind fun d => AlgemeneTermijnenwet.einddag d (.dagen 3)

/-- Art. 7:2 lid 2: kan de koper op dag `d` zonder reden ontbinden? Leeskeuze: ook al voor de terhandstelling, want de termijn beperkt het recht en geeft het niet. -/
@[artikel "7:2" 2]
def magOntbinden (b : Woningbedenktijd) (d : Dag) : Bool := b.heeftRecht && decide (b.gesloten ≤ d) && b.laatsteDag.all (d ≤ ·)

end Woningbedenktijd

/-- **Drie dagen worden er rond Pasen zes.** Akte op donderdag 2 april 2026: de koper kan nog tot en met woensdag 8 april van de koop af; bij een akte op maandag 2 maart tot en met donderdag 5 maart. Zolang hij de akte niet heeft, loopt er geen termijn. -/
theorem art7_2_pasen (d : Dag) (h : 100 ≤ d) : let b (g : Datum) : Woningbedenktijd := { gesloten := g.nr, terHandGesteld := some g.nr }
    (b ⟨2026, 4, 2⟩).laatsteDag = some (Datum.nr ⟨2026, 4, 8⟩) ∧ (b ⟨2026, 3, 2⟩).laatsteDag = some (Datum.nr ⟨2026, 3, 5⟩) ∧ (b ⟨2026, 3, 2⟩).magOntbinden (Datum.nr ⟨2026, 3, 5⟩) = true ∧ (b ⟨2026, 3, 2⟩).magOntbinden (Datum.nr ⟨2026, 3, 6⟩) = false ∧
    (b ⟨2026, 3, 2⟩).magOntbinden (Datum.nr ⟨2026, 3, 1⟩) = false ∧ ({ gesloten := 100, terHandGesteld := none } : Woningbedenktijd).magOntbinden d = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp [Woningbedenktijd.magOntbinden, Woningbedenktijd.heeftRecht, Woningbedenktijd.laatsteDag, h]; decide

/-- **Zonder ontvangstbewijs hoeft de verkoper de akte niet af te geven, als hij erom vroeg, maar dan begint de bedenktijd ook niet.** Vroeg hij er niet om, dan moet de koper haar gewoon krijgen. Een belegger heeft dit recht niet. -/
theorem art7_2_lid2_ontvangstbewijs (a : Bool) (d : Dag) (h : 100 ≤ d) : ({} : Woningkoop).moetAkteGeven true false = false ∧ ({} : Woningkoop).moetAkteGeven true true = true ∧ ({} : Woningkoop).moetAkteGeven false a = true ∧ ({ koper := ⟨true, true⟩ } : Woningkoop).moetAkteGeven false a = false ∧
    ({ gesloten := 100, terHandGesteld := none } : Woningbedenktijd).magOntbinden d = true := ⟨rfl, rfl, rfl, rfl, (art7_2_pasen d h).2.2.2.2.2⟩

/-- **Twee keer bedenken over hetzelfde huis kan pas na een half jaar.** Ontbonden op 2 maart 2026: een nieuwe koop op 2 september geeft geen bedenktijd, een op 3 september wel. -/
theorem art7_2_tweedeKeer : let b (g : Datum) : Woningbedenktijd := { gesloten := g.nr, terHandGesteld := some g.nr, eerderOntbonden := some (Datum.nr ⟨2026, 3, 2⟩) }
    (b ⟨2026, 9, 2⟩).heeftRecht = false ∧ (b ⟨2026, 9, 3⟩).heeftRecht = true ∧ (b ⟨2026, 9, 2⟩).magOntbinden (Datum.nr ⟨2026, 9, 2⟩) = false := by decide +kernel


/-! ## Nieuwbouw en betaling (art. 7:8 en 7:26 lid 3–6) -/

/-- Art. 7:8: gelden bij de koop van een woning de regels voor de bouw (art. 7:767 en 7:768)? Bij een nieuw gebouwde of nog te bouwen woning en een consument. De uitzonderingen van art. 7:2 lid 5 staan hier niet. -/
@[artikel "7:8"]
def Woningkoop.nieuwbouwregels (k : Woningkoop) (nieuwOfTeBouwen : Bool) : Bool := k.koper.consument && k.woning && nieuwOfTeBouwen

/-- Art. 7:26 lid 4–6: geldt voor deze koop het verbod van vooruitbetaling? Ook bij lidmaatschapsrechten (lid 5), niet bij een timeshare, vakantieproduct of uitwisseling (lid 6). Huurkoop en veiling zijn hier, anders dan in art. 7:2 lid 5, niet uitgezonderd. -/
@[artikel "7:26" 4, artikel "7:26" 5, artikel "7:26" 6]
def Woningkoop.geenVooruitbetaling (k : Woningkoop) : Bool :=
  k.koper.consument && (k.woning || k.lidmaatschapsrecht) && !(k.deeltijd == some .gebruikInDeeltijd || k.deeltijd == some .vakantieproduct || k.deeltijd == some .uitwisseling)

/-- De drie regels voor een woning waarvan niet ten nadele van de koper mag worden afgeweken, behalve in een standaardregeling. -/
@[artikel "7:2" 4, artikel "7:8", artikel "7:26" 4]
inductive Woningregel where
  /-- Art. 7:2 lid 1–3: de schriftelijke vorm en de bedenktijd. -/
  | vormEnBedenktijd
  /-- Art. 7:8: de regels voor de bouw (art. 7:767 en 7:768). -/
  | bouw (nieuwOfTeBouwen : Bool)
  /-- Art. 7:26 lid 4, eerste zin: geen vooruitbetaling en hoogstens 10% als waarborg. -/
  | geenVooruitbetaling
  deriving DecidableEq, Repr

/-- Geldt de regel voor deze koop? Elke regel heeft een eigen kring: art. 7:2 lid 5 zondert andere kopen uit dan art. 7:26 lid 6, en art. 7:8 gaat alleen over een onroerende zaak. -/
@[artikel "7:2" 5, artikel "7:8", artikel "7:26" 6]
def Woningkoop.regelGeldt (k : Woningkoop) : Woningregel → Bool
  | .vormEnBedenktijd => k.beschermd
  | .bouw nieuw => k.nieuwbouwregels nieuw
  | .geenVooruitbetaling => k.geenVooruitbetaling

/-- Art. 7:2 lid 4, 7:8 en 7:26 lid 4 (met lid 5): het gevolg van een beding dat ten nadele van de koper van deze regel afwijkt. Alleen een standaardregeling (art. 6:214) mag dat. -/
@[artikel "7:2" 4, artikel "7:8", artikel "7:26" 4, artikel "7:26" 5]
def Woningkoop.beding (k : Woningkoop) (regel : Woningregel) (tenNadeleKoper inStandaardregeling : Bool) : Geldigheid := if k.regelGeldt regel then halfdwingend tenNadeleKoper inStandaardregeling else .geldig

/-- **Afstand doen van de bedenktijd kan niet**, ook niet tegen korting. Een standaardregeling geldt pas als zij is goedgekeurd en bekendgemaakt. -/
theorem art7_2_lid4_afstand (g : Bool) : ({} : Woningkoop).beding .vormEnBedenktijd true (art6_214_geldt true true true g false) = .vernietigbaar ∧ ({} : Woningkoop).beding .vormEnBedenktijd true (art6_214_geldt true true true true true) = .geldig ∧
    ({} : Woningkoop).beding .vormEnBedenktijd false false = .geldig ∧ ({ koper := ⟨true, true⟩ } : Woningkoop).beding .vormEnBedenktijd true false = .geldig := by cases g <;> decide

/-- **Op een veiling mag de verkoper de bedenktijd weglaten, maar niet de hele prijs vooruit vragen**, en bij huurkoop ook niet. Bij een vakantieproduct is het andersom. Wie een flatrecht koopt, heeft wel de regel over vooruitbetaling maar niet die over nieuwbouw. -/
theorem art7_26_lid4_beding (h v n : Bool) : let veiling : Woningkoop := { huurkoop := h, notarieleVeiling := v }; let vakantie : Woningkoop := { deeltijd := some .vakantieproduct }; let flatrecht : Woningkoop := { woning := false, lidmaatschapsrecht := true }
    veiling.beding .geenVooruitbetaling true false = .vernietigbaar ∧ veiling.beding (.bouw true) true false = .vernietigbaar ∧ veiling.beding .vormEnBedenktijd true false = (if h || v then .geldig else .vernietigbaar) ∧ veiling.beding .geenVooruitbetaling true true = .geldig ∧
    vakantie.beding .geenVooruitbetaling true false = .geldig ∧ vakantie.beding .vormEnBedenktijd true false = .vernietigbaar ∧ flatrecht.beding .geenVooruitbetaling true false = .vernietigbaar ∧ flatrecht.beding (.bouw n) true false = .geldig ∧
    veiling.beding (.bouw false) true false = .geldig := by cases h <;> cases v <;> cases n <;> decide

/-- Art. 7:8 en 7:26 lid 4: hoeveel de koper voor de overdracht hoogstens moet betalen, als `bedongen` is afgesproken. Bij nieuwbouw naar de voortgang en de waarde van wat al is overgedragen (art. 7:767), anders niets. Leeskeuze: bij nieuwbouw gaat art. 7:8 als bijzondere regel voor. -/
@[artikel "7:8", artikel "7:26" 4]
def Woningkoop.voorOverdracht (k : Woningkoop) (nieuwOfTeBouwen : Bool) (bedongen voortgang waardeOvergedragen : Nat) : Nat :=
  if k.nieuwbouwregels nieuwOfTeBouwen then min bedongen (art7_767_verplichtTot voortgang waardeOvergedragen) else if k.geenVooruitbetaling then 0 else bedongen

/-- Art. 7:26 lid 4: de waarborg (depot bij de notaris of een bankgarantie) die kan worden bedongen: ten hoogste 10% van de koopprijs. -/
@[artikel "7:26" 4]
def Woningkoop.waarborg (k : Woningkoop) (prijs bedongen : Nat) : Nat := if k.geenVooruitbetaling then min bedongen (tienProcentDepot prijs) else bedongen

/-- **Een aanbetaling aan de verkoper van een huis hoeft niet, 10% bij de notaris wel.** Van € 400.000 is dat € 40.000. Wie toch € 20.000 aan de verkoper betaalde, kan het terugvragen. Bij nieuwbouw betaalt de koper naar de voortgang en houdt hij de laatste 5% bij de notaris. -/
theorem art7_26_lid4_waarborg : let k : Woningkoop := {}
    k.voorOverdracht false 2000000 0 0 = 0 ∧ teVeelBetaald 2000000 (k.voorOverdracht false 2000000 0 0) = some (.geldsom 2000000) ∧ k.waarborg 40000000 6000000 = 4000000 ∧ k.waarborg 40000000 3000000 = 3000000 ∧
    k.voorOverdracht true 20000000 5000000 8000000 = 8000000 ∧ k.voorOverdracht true 3000000 5000000 8000000 = 3000000 ∧ art7_768_depot 40000000 4000000 = 2000000 ∧
    ({ koper := ⟨false, true⟩ } : Woningkoop).voorOverdracht true 2000000 0 0 = 2000000 ∧ ({ koper := ⟨false, true⟩ } : Woningkoop).waarborg 40000000 6000000 = 6000000 := by decide

/-- **Wie op een veiling een huis koopt, heeft geen bedenktijd maar hoeft ook niet vooruit te betalen.** Bij een timeshare gelden beide regels niet, bij een vakantieproduct alleen de bedenktijd en bij bijstand allebei wel. -/
theorem art7_26_lid6_verschil (h v : Bool) : let k : Woningkoop := { huurkoop := h, notarieleVeiling := v }
    k.geenVooruitbetaling = true ∧ k.beschermd = (!h && !v) ∧ [Deeltijdsoort.gebruikInDeeltijd, .vakantieproduct, .uitwisseling, .bijstandBijVerhandelen].map (fun s => ({ deeltijd := some s } : Woningkoop).geenVooruitbetaling) = [false, false, false, true] ∧
    ({ woning := false, lidmaatschapsrecht := true } : Woningkoop).geenVooruitbetaling = true ∧ ({ woning := false, lidmaatschapsrecht := true } : Woningkoop).nieuwbouwregels true = false := by cases h <;> cases v <;> decide

/-- Art. 7:26 lid 3: komt de betaling bij een notariële overdracht op tijd? Uiterlijk bij het tekenen moet het geld uit de macht van de koper zijn; in de macht van de verkoper hoeft het pas na de inschrijving. -/
@[artikel "7:26" 3]
def art7_26_lid3_tijdig (uitMachtKoper getekend : Dag) : Bool := decide (uitMachtKoper ≤ getekend)

/-- Art. 7:26 lid 3: vanaf wanneer kan de verkoper het geld opeisen: na de inschrijving; `none`: nog niet ingeschreven. -/
@[artikel "7:26" 3]
def art7_26_lid3_naarVerkoper (g : Goed) (geleverd ingeschreven : Option Dag) : Option Dag := if g.registergoed then ingeschreven else geleverd

/-- **De verkoper van een huis krijgt zijn geld pas als de akte in het register staat**; bij een fiets is dat bij de levering. -/
theorem art7_26_lid3_notaris (t : Dag) (i : Option Dag) : art7_26_lid3_tijdig t t = true ∧ art7_26_lid3_tijdig (t + 1) t = false ∧ art7_26_lid3_naarVerkoper voorbeeldGrond (some t) none = none ∧ art7_26_lid3_naarVerkoper voorbeeldGrond none i = i ∧
    art7_26_lid3_naarVerkoper voorbeeldFiets (some t) none = some t := by
  refine ⟨by simp [art7_26_lid3_tijdig], ?_, rfl, rfl, rfl⟩
  simp [art7_26_lid3_tijdig, Nat.not_succ_le_self]

/-! ## De koop in het register (art. 7:3) -/

/-- De verklaring van een notaris onder de koopakte (art. 7:3 lid 6). -/
@[artikel "7:3" 6]
structure Notarisverklaring where
  ondertekend : Bool := true
  gedateerd : Bool := true
  /-- Naam en voornamen van de notaris. -/
  naamEnVoornamen : Bool := true
  standplaats : Bool := true
  kwaliteit : Bool := true
  /-- Er staat in dat lid 1, 2 en 5 niet aan inschrijving in de weg staan. -/
  geenBeletselVerklaard : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:3 lid 6: is de koop met deze verklaring in te schrijven? -/
@[artikel "7:3" 6]
def Notarisverklaring.volstaat (n : Notarisverklaring) : Bool := n.ondertekend && n.gedateerd && n.naamEnVoornamen && n.standplaats && n.kwaliteit && n.geenBeletselVerklaard

/-- Een koop die ter inschrijving wordt aangeboden. -/
@[artikel "7:3" 1, artikel "7:3" 2, artikel "7:3" 5, artikel "7:3" 6]
structure Koopinschrijving where
  goed : Goed
  /-- Lid 1: de verkoper heeft het goed zelf nog niet, zodat het voor hem een toekomstig goed is. -/
  toekomstig : Bool := false
  /-- Lid 2: de bedenktijd, als het om de koop van een woning gaat. -/
  bedenktijd : Option Woningbedenktijd := none
  /-- Lid 2: de akte is opgesteld en medeondertekend door een in Nederland gevestigde notaris. -/
  notarisTekendeMee : Bool := false
  /-- Lid 6: de verklaring van een notaris onder de akte; `none`: die staat er niet. -/
  notarisverklaring : Option Notarisverklaring := some {}
  /-- Lid 5: de laatste dag waarop een eerdere inschrijving tussen dezelfde partijen voor hetzelfde goed nog werkte (`art7_3_lid4_werkt`), als zij haar werking heeft verloren. -/
  eerderWerkteTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:3 lid 1, 2, 5 en 6: kan de koop op dag `d` worden ingeschreven? Tijdens de bedenktijd alleen met een akte van een Nederlandse notaris; zolang de akte niet ter hand is gesteld, loopt die nog. -/
@[artikel "7:3" 1, artikel "7:3" 2, artikel "7:3" 5, artikel "7:3" 6]
def Koopinschrijving.mogelijk (i : Koopinschrijving) (d : Dag) : Bool :=
  i.goed.registergoed && (!i.toekomstig || art3_97_bijVoorbaat i.goed false) && (!i.bedenktijd.any (·.magOntbinden d) || i.notarisTekendeMee) && i.notarisverklaring.any (·.volstaat) && i.eerderWerkteTot.all fun v => decide (maandenLater v 6 < d)

/-- **De koop van een huis kan het register in, die van een auto niet, en die van een huis dat de verkoper zelf nog moet kopen ook niet.** Zonder deze bepaling zou het niet kunnen: een koop geeft alleen persoonlijke rechten (art. 3:17 lid 2). -/
theorem art7_3_lid1_register (g : Goed) (d : Dag) : ({ goed := voorbeeldGrond } : Koopinschrijving).mogelijk d = true ∧ ({ goed := voorbeeldFiets } : Koopinschrijving).mogelijk d = false ∧ ({ goed := g, toekomstig := true } : Koopinschrijving).mogelijk d = false ∧
    ({ goed := voorbeeldGrond, notarisverklaring := none } : Koopinschrijving).mogelijk d = false ∧ InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false ∧ InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar (({ goed := voorbeeldGrond } : Koopinschrijving).mogelijk d) = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  cases h : g.registergoed <;> simp [Koopinschrijving.mogelijk, art3_97_bijVoorbaat, h]

/-- **Eén ontbrekend gegeven in de notarisverklaring houdt de koop uit het register**: de handtekening, de datum, de naam, de standplaats, de kwaliteit of de verklaring zelf. -/
theorem art7_3_lid6_verklaring (d : Dag) : let kan (n : Notarisverklaring) := ({ goed := voorbeeldGrond, notarisverklaring := some n } : Koopinschrijving).mogelijk d
    kan {} = true ∧ kan { ondertekend := false } = false ∧ kan { gedateerd := false } = false ∧ kan { naamEnVoornamen := false } = false ∧ kan { standplaats := false } = false ∧ kan { kwaliteit := false } = false ∧ kan { geenBeletselVerklaard := false } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **In de bedenktijd kan alleen een koopakte van de notaris worden ingeschreven, daarna ook die van de makelaar.** Akte op maandag 2 maart 2026. -/
theorem art7_3_lid2_makelaar : let i (n : Bool) : Koopinschrijving := { goed := voorbeeldGrond, bedenktijd := some { gesloten := Datum.nr ⟨2026, 3, 2⟩, terHandGesteld := some (Datum.nr ⟨2026, 3, 2⟩) }, notarisTekendeMee := n }
    (i false).mogelijk (Datum.nr ⟨2026, 3, 5⟩) = false ∧ (i true).mogelijk (Datum.nr ⟨2026, 3, 5⟩) = true ∧ (i false).mogelijk (Datum.nr ⟨2026, 3, 6⟩) = true := by decide +kernel

/-- Een vervreemding of bezwaring door de verkoper aan een ander (art. 7:3 lid 3 onder a). -/
@[artikel "7:3" 3]
structure AndereVervreemding where
  /-- De dag waarop zij tot stand kwam. -/
  op : Dag
  /-- Zij volgt uit een koop die eerder is ingeschreven. -/
  uitEerderIngeschrevenKoop : Bool := false
  /-- Het recht op levering van die ander. -/
  leveringsrecht : Leveringsrecht
  /-- De koper kende dat recht toen zijn koop werd ingeschreven. -/
  koperKende : Bool := false
  /-- Op dat tijdstip was het proces-verbaal van een conservatoir beslag tot levering ervoor ingeschreven. -/
  beslagTotLevering : Bool := false
  deriving DecidableEq, Repr

/-- Wat iemand tegen de koper wil inroepen wiens koop is ingeschreven (art. 7:3 lid 3). -/
@[artikel "7:3" 3]
inductive LaterFeit where
  /-- a -/
  | vervreemding (v : AndereVervreemding)
  /-- b: een vervreemding of bezwaring als vervolg op die van onder a. `op` beschrijft die eerste vervreemding door de verkoper, niet het vervolg: alleen daarvan hangt af of de koper beschermd is. -/
  | vervolg (op : AndereVervreemding)
  /-- c: een onderbewindstelling, op deze dag tot stand gekomen. `inRegister`: de dag van haar inschrijving. `registerErna`: is dat de dag waarop ook de koop is ingeschreven, dan kwam het bewind later op die dag in het register. -/
  | bewind (op : Dag) (inRegister : Option Dag) (koperKende : Bool) (registerErna : Bool := false)
  /-- d: verhuring of verpachting. -/
  | verhuur (op : Dag)
  /-- e: een kwalitatieve verplichting (art. 6:252). -/
  | kwalitatieveVerplichting (k : KwalitatieveVerplichting)
  /-- f: een beslag; de dag waarop het proces-verbaal is ingeschreven. -/
  | beslag (inRegister : Dag)
  /-- g: faillissement, surseance of schuldsanering van de verkoper. -/
  | insolventie (uitgesproken : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:3 lid 3 onder a en c–f: kwam het feit "na de inschrijving"? Onder a en c–f telt het tijdstip, dus ook later op dezelfde dag (`zelfdeDagErna`). Onder g staat iets anders: "na de dag waarop de koop is ingeschreven". -/
@[artikel "7:3" 3, simp]
def art7_3_lid3_na (ingeschreven op : Dag) (zelfdeDagErna : Bool) : Bool := decide (ingeschreven < op) || (zelfdeDagErna && decide (op = ingeschreven))

/-- Art. 7:3 lid 3 onder a: is de koper tegen deze vervreemding beschermd? Niet als zij uit een eerder ingeschreven koop volgt, of uit een ouder recht op levering (art. 3:298) dat hij kende of waarvoor al beslag was ingeschreven. -/
@[artikel "7:3" 3]
def AndereVervreemding.afgeweerd (v : AndereVervreemding) (ingeschreven : Dag) (eigen : Leveringsrecht) (zelfdeDagErna : Bool := false) : Bool :=
  art7_3_lid3_na ingeschreven v.op zelfdeDagErna && !v.uitEerderIngeschrevenKoop && !(art3_298_voorrang eigen v.leveringsrecht == .laatstgenoemde && (v.koperKende || v.beslagTotLevering))

/-- Art. 7:3 lid 3: kan het feit niet tegen de koper worden ingeroepen, zolang de inschrijving haar werking heeft? `eigen`: zijn eigen recht op levering. `zelfdeDagErna`: het feit is van de dag van de inschrijving zelf, maar kwam later op die dag; bij een bewind gaat dat over
het ontstaan, en `registerErna` over zijn inschrijving. Een faillissement van diezelfde dag telt hoe dan ook tegen de koper. -/
@[artikel "7:3" 3]
def LaterFeit.afgeweerd (f : LaterFeit) (ingeschreven : Dag) (eigen : Leveringsrecht) (zelfdeDagErna : Bool := false) : Bool := match f with
  | .vervreemding v | .vervolg v => v.afgeweerd ingeschreven eigen zelfdeDagErna
  | .bewind op register kende registerErna => art7_3_lid3_na ingeschreven op zelfdeDagErna || (!register.any (!art7_3_lid3_na ingeschreven · registerErna) && !kende)
  | .verhuur op => art7_3_lid3_na ingeschreven op zelfdeDagErna
  | .kwalitatieveVerplichting k => k.ingeschrevenOp.any (art7_3_lid3_na ingeschreven · zelfdeDagErna)
  | .beslag d => art7_3_lid3_na ingeschreven d zelfdeDagErna
  | .insolventie d => decide (ingeschreven < d)

/-- Art. 7:3 lid 4: heeft de inschrijving, beoordeeld op dag `d`, haar werking? Zij vervalt met terugwerkende kracht als het goed niet binnen zes maanden is geleverd; dan geldt de koop ook niet als kenbaar uit het register (tweede zin, `art7_3_lid4_goedeTrouw`). -/
@[artikel "7:3" 4]
def art7_3_lid4_werkt (ingeschreven : Dag) (geleverd : Option Dag) (d : Dag) : Bool := decide (ingeschreven ≤ d) && (geleverd.any (· ≤ maandenLater ingeschreven 6) || decide (d ≤ maandenLater ingeschreven 6))

/-- Art. 7:3 lid 3 en 4 samen: is de koper op dag `d` tegen dit feit beschermd? -/
@[artikel "7:3" 3, artikel "7:3" 4]
def LaterFeit.koperBeschermd (f : LaterFeit) (ingeschreven : Dag) (eigen : Leveringsrecht) (geleverd : Option Dag) (d : Dag) (zelfdeDagErna : Bool := false) : Bool := f.afgeweerd ingeschreven eigen zelfdeDagErna && art7_3_lid4_werkt ingeschreven geleverd d

/-- Art. 7:3 lid 4, tweede zin, met art. 3:23: kan iemand die het goed op dag `verkregen` van de verkoper kreeg, op dag `d` volhouden dat hij de koop niet kende? Niet als die toen in het register stond, tenzij de inschrijving haar werking heeft verloren: dan wordt de koop "niet geacht kenbaar te zijn
door raadpleging van de openbare registers". Wie de koop echt kende, blijft te kwader trouw. `zelfdeDagErna`: hij kreeg het op de dag van de inschrijving, maar later op die dag; anders stond de koop er toen nog niet. -/
@[artikel "7:3" 4]
def art7_3_lid4_goedeTrouw (w : Wetenschap) (ingeschreven : Dag) (geleverd : Option Dag) (verkregen d : Dag) (zelfdeDagErna : Bool := false) : Bool := art3_23_teGoederTrouw w (art7_3_lid3_na ingeschreven verkregen zelfdeDagErna && art7_3_lid4_werkt ingeschreven geleverd d)

/-- **Verkoopt de verkoper het huis nog een keer, gaat hij failliet of legt een schuldeiser beslag, dan houdt de ingeschreven koper zijn huis.** Een huurder of een bouwverbod van na de inschrijving deert hem ook niet. Wat op de dag zelf al vóór de inschrijving was gebeurd, telt niet als "na". -/
theorem art7_3_lid3_beschermd (i d : Dag) (e a : Leveringsrecht) (k : Bool) (h : i < d) : (LaterFeit.insolventie d).afgeweerd i e = true ∧ (LaterFeit.beslag d).afgeweerd i e = true ∧ (LaterFeit.verhuur d).afgeweerd i e = true ∧ (LaterFeit.bewind d none k).afgeweerd i e = true ∧
    (LaterFeit.kwalitatieveVerplichting { goed := voorbeeldGrond, ingeschrevenOp := some d }).afgeweerd i e = true ∧ (LaterFeit.vervreemding { op := d, leveringsrecht := a }).afgeweerd i e = true ∧ (LaterFeit.vervolg { op := d, leveringsrecht := a }).afgeweerd i e = true ∧
    (LaterFeit.insolventie i).afgeweerd i e = false ∧ (LaterFeit.beslag i).afgeweerd i e = false ∧ (LaterFeit.verhuur i).afgeweerd i e = false ∧ (LaterFeit.kwalitatieveVerplichting { goed := voorbeeldGrond, ingeschrevenOp := some i }).afgeweerd i e = false ∧
    (LaterFeit.vervreemding { op := i, leveringsrecht := a }).afgeweerd i e = false := by
  simp [LaterFeit.afgeweerd, AndereVervreemding.afgeweerd, h]

/-- **'s Ochtends ingeschreven en 's middags beslag gelegd: de koper wint, maar van een faillissement van die dag niet.** Onder a en c–f telt "na de inschrijving", onder g "na de dag waarop de koop is ingeschreven". -/
theorem art7_3_lid3_zelfdeDag (i : Dag) (e a : Leveringsrecht) (z : Bool) : (LaterFeit.vervreemding { op := i, leveringsrecht := a }).afgeweerd i e z = z ∧ (LaterFeit.vervolg { op := i, leveringsrecht := a }).afgeweerd i e z = z ∧ (LaterFeit.bewind i (some i) true).afgeweerd i e z = z ∧
    (LaterFeit.verhuur i).afgeweerd i e z = z ∧ (LaterFeit.kwalitatieveVerplichting { goed := voorbeeldGrond, ingeschrevenOp := some i }).afgeweerd i e z = z ∧ (LaterFeit.beslag i).afgeweerd i e z = z ∧ (LaterFeit.insolventie i).afgeweerd i e z = false ∧
    (LaterFeit.bewind 5 (some 20) false z).afgeweerd 20 e = z ∧ (LaterFeit.bewind 5 (some 20) false).afgeweerd 20 e z = false ∧ (LaterFeit.beslag 5).afgeweerd 20 e z = false := by
  cases z <;> simp [LaterFeit.afgeweerd, AndereVervreemding.afgeweerd]

/-- **Wie weet dat het huis al aan een ander was verkocht, wint niet door zijn eigen koop snel in te schrijven.** Wist hij het niet, dan wint hij wel, tenzij de eerste koper al beslag tot levering had laten inschrijven. Is het recht van de ander jonger, dan maakt weten niets uit. -/
theorem art7_3_lid3_ouderRecht (b : Bool) : let eigen : Leveringsrecht := { schuldeiser := "koper", ontstaan := 10 }; let ouder : Leveringsrecht := { schuldeiser := "eerste koper", ontstaan := 5 }; let jonger : Leveringsrecht := { schuldeiser := "derde koper", ontstaan := 15 }
    ({ op := 30, leveringsrecht := ouder, koperKende := true } : AndereVervreemding).afgeweerd 20 eigen = false ∧ ({ op := 30, leveringsrecht := ouder } : AndereVervreemding).afgeweerd 20 eigen = true ∧ ({ op := 30, leveringsrecht := ouder, beslagTotLevering := true } : AndereVervreemding).afgeweerd 20 eigen = false ∧
    ({ op := 30, leveringsrecht := jonger, koperKende := b } : AndereVervreemding).afgeweerd 20 eigen = true ∧ ({ op := 30, leveringsrecht := jonger, uitEerderIngeschrevenKoop := true } : AndereVervreemding).afgeweerd 20 eigen = false := by cases b <;> decide

/-- **Een bouwverbod dat nooit in het register kwam, valt niet onder deze lijst** (art. 7:3 lid 3 onder e noemt alleen een ingeschreven beding). Het bindt de koper ook niet: daarvoor is inschrijving nodig (art. 6:252 lid 2). -/
theorem art7_3_lid3_nietIngeschreven (i : Dag) (e : Leveringsrecht) (z : Bool) : (LaterFeit.kwalitatieveVerplichting { goed := voorbeeldGrond, ingeschrevenOp := none }).afgeweerd i e z = false := rfl

/-- **Levert de tweede koper het huis door, dan helpt dat de derde niet**: het vervolg deelt het lot van de vervreemding door de verkoper (art. 7:3 lid 3 onder b). Kon die wel tegen de koper worden ingeroepen, dan het vervolg ook. -/
theorem art7_3_lid3_vervolg (v : AndereVervreemding) (i : Dag) (e : Leveringsrecht) (z : Bool) : (LaterFeit.vervolg v).afgeweerd i e z = (LaterFeit.vervreemding v).afgeweerd i e z := rfl

/-- **Bewind om 9 uur, koop om 10 uur in het register, bewind om 11 uur: wist de koper ervan, dan werkt het tegen hem, anders niet.** Dat het bewind pas na de koop in het register kwam, maakt het zelf nog niet later. Ontstond het pas na 10 uur, dan is de koper ook beschermd als hij het zag aankomen. -/
theorem art7_3_lid3_bewindZelfdeDag (i : Dag) (e : Leveringsrecht) (k r : Bool) : (LaterFeit.bewind i (some i) k true).afgeweerd i e false = !k ∧ (LaterFeit.bewind i (some i) k false).afgeweerd i e false = false ∧ (LaterFeit.bewind i (some i) k r).afgeweerd i e true = true := by
  cases k <;> cases r <;> simp [LaterFeit.afgeweerd]

/-- Een ouder bewind werkt tegen de koper als het toen in het register stond of als hij het kende. -/
theorem art7_3_lid3_bewind (i : Dag) (e : Leveringsrecht) : (LaterFeit.bewind i (some i) false).afgeweerd i e = false ∧ (LaterFeit.bewind i none true).afgeweerd i e = false ∧ (LaterFeit.bewind i none false).afgeweerd i e = true ∧ (LaterFeit.bewind i (some (i + 1)) false).afgeweerd i e = true := by
  simp [LaterFeit.afgeweerd]

/-- **De bescherming duurt zes maanden, en daarna is het alsof zij er nooit was.** Ingeschreven op 2 maart 2026, verkoper failliet op 1 april. Wordt op 2 september geleverd, dan is de koper veilig; levert men op 3 september, dan niet. Een nieuwe inschrijving kan pas na nog eens zes maanden. -/
theorem art7_3_lid4_halfJaar : let i := Datum.nr ⟨2026, 3, 2⟩; let f : LaterFeit := .insolventie (Datum.nr ⟨2026, 4, 1⟩); let e : Leveringsrecht := { schuldeiser := "koper", ontstaan := i }; let na := Datum.nr ⟨2026, 10, 1⟩
    f.koperBeschermd i e (some (Datum.nr ⟨2026, 9, 2⟩)) na = true ∧ f.koperBeschermd i e (some (Datum.nr ⟨2026, 9, 3⟩)) na = false ∧ f.koperBeschermd i e none (Datum.nr ⟨2026, 9, 2⟩) = true ∧ f.koperBeschermd i e none (Datum.nr ⟨2026, 9, 3⟩) = false ∧ f.koperBeschermd i e none (i - 1) = false ∧ art7_3_lid4_werkt i none i = true ∧
    let laatste := maandenLater i 6; let opnieuw : Koopinschrijving := { goed := voorbeeldGrond, eerderWerkteTot := some laatste }
    art7_3_lid4_werkt i none laatste = true ∧ art7_3_lid4_werkt i none (laatste + 1) = false ∧ opnieuw.mogelijk (Datum.nr ⟨2027, 3, 2⟩) = false ∧ opnieuw.mogelijk (Datum.nr ⟨2027, 3, 3⟩) = true := by decide +kernel

/-- **Wie het huis kocht terwijl een eerdere koop in het register stond, geldt als gewaarschuwd, tot die inschrijving vervalt.** Ingeschreven op 2 maart 2026, tweede koper op 1 april. Is er op 2 september niet geleverd, dan mag die zeggen dat hij van niets wist, tenzij hij de koop echt kende. -/
theorem art7_3_lid4_kenbaar : let i := Datum.nr ⟨2026, 3, 2⟩; let v := Datum.nr ⟨2026, 4, 1⟩; let vroeg := Datum.nr ⟨2026, 3, 1⟩
    art7_3_lid4_goedeTrouw {} i none v (Datum.nr ⟨2026, 9, 2⟩) = false ∧ art7_3_lid4_goedeTrouw {} i none v (Datum.nr ⟨2026, 9, 3⟩) = true ∧ art7_3_lid4_goedeTrouw { kende := true } i none v (Datum.nr ⟨2026, 9, 3⟩) = false ∧
    art7_3_lid4_goedeTrouw {} i (some (Datum.nr ⟨2026, 9, 2⟩)) v (Datum.nr ⟨2030, 1, 1⟩) = false ∧ art7_3_lid4_goedeTrouw {} i none i i true = false ∧ art7_3_lid4_goedeTrouw {} i none i i false = true ∧ art7_3_lid4_goedeTrouw {} i none vroeg v = true := by decide +kernel

/-- Art. 7:3 lid 1, tweede zin: het gevolg van een beding dat de koper van een woning de inschrijving verbiedt. Ook een standaardregeling mag hier niet afwijken, en lidmaatschapsrechten, veiling en huurkoop staan er niet als uitzondering. -/
@[artikel "7:3" 1]
def art7_3_lid1_beding (k : Woningkoop) (tenNadeleKoper : Bool) : Geldigheid := if k.koper.consument && k.woning then halfdwingend tenNadeleKoper false else .geldig

/-- **"De koper mag de koop niet inschrijven" is bij een woning vernietigbaar, ook op de veiling; bij een kantoor mag het.** -/
theorem art7_3_lid1_inschrijfverbod (h v : Bool) : art7_3_lid1_beding { huurkoop := h, notarieleVeiling := v } true = .vernietigbaar ∧ art7_3_lid1_beding { woning := false } true = .geldig ∧ art7_3_lid1_beding { koper := ⟨false, true⟩ } true = .geldig := by cases h <;> cases v <;> decide

end Wetgeving.BurgerlijkWetboek
