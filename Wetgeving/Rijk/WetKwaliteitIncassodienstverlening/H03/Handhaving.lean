import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Boete
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Toelating

/-!
# Wet kwaliteit incassodienstverlening: toezicht, dwangsom en boete (art. 14–16)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

In de geldende tekst staan art. 14–18 in hoofdstuk 3; een hoofdstuk 4 is er niet.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

open WetboekVanStrafrecht (Boetecategorie art23_lid4_bedrag)

/-! ## Wie houdt toezicht en wie straft (art. 14 en 15) -/

/-- Wie op de naleving toeziet (art. 14). -/
@[artikel "14" 1, artikel "14" 2]
inductive Toezichthouder where
  /-- Lid 1: ambtenaren die de minister in de Staatscourant aanwijst. -/
  | aangewezenAmbtenaar
  /-- Lid 2 onder a: personen van het Bureau Financieel Toezicht (art. 30a Gerechtsdeurwaarderswet). -/
  | persoonBFT
  /-- Lid 2 onder b: de deken van de orde in het arrondissement. -/
  | deken
  deriving DecidableEq, Repr

/-- Art. 14 lid 1 en 2. -/
@[artikel "14" 1, artikel "14" 2]
def art14_toezichthouder : Beroep → Toezichthouder
  | .incassobureau => .aangewezenAmbtenaar
  | .gerechtsdeurwaarder => .persoonBFT
  | .advocaat => .deken

vereist Gerechtsdeurwaarderswet art "30a" voor art14_toezichthouder omdat "art. 14 lid 2 onder a: de personen van het Bureau"
vereist Advocatenwet art "45a" lid 1 voor art14_toezichthouder omdat "art. 1 en 14 lid 2 onder b: de deken"

/-- Art. 14 lid 3: tegenover de deken geldt de geheimhoudingsplicht van de advocaat niet, en de deken krijgt zelf zo'n plicht (art. 45a lid 2
Advocatenwet). Uitkomst: kan de ondervraagde zich op zijn beroepsgeheim beroepen? -/
@[artikel "14" 3]
def art14_lid3_beroepsgeheim (t : Toezichthouder) (heeftBeroepsgeheim : Bool) : Bool := heeftBeroepsgeheim && t != .deken

vereist Advocatenwet art "45a" lid 2 voor art14_lid3_beroepsgeheim omdat "van overeenkomstige toepassing"

/-- **Een advocaat moet zijn deken antwoord geven**, ook over wat onder zijn beroepsgeheim valt, zolang de vraag redelijk is (art. 5:20 Awb). -/
theorem art14_lid3_advocaat (g : Bool) :
    Awb.art5_20_medewerkingsplicht true true (art14_lid3_beroepsgeheim (art14_toezichthouder .advocaat) g) = true := by cases g <;> rfl

/-- Het orgaan dat een dwangsom of boete oplegt. -/
@[artikel "15" 1, artikel "15" 2]
inductive Sanctieorgaan where
  | minister | bureauFinancieelToezicht | deken
  deriving DecidableEq, Repr

/-- Art. 15 lid 1 en 2, en 16 lid 2. -/
@[artikel "15" 1, artikel "15" 2, artikel "16" 2]
def art15_orgaan : Beroep → Sanctieorgaan
  | .incassobureau => .minister
  | .gerechtsdeurwaarder => .bureauFinancieelToezicht
  | .advocaat => .deken

/-- **De deken controleert en straft zelf.** Bij de andere twee zijn het toezicht en de sanctie verdeeld over personen en hun orgaan. -/
theorem art15_volgtToezicht (b : Beroep) : art15_orgaan b = .deken ↔ art14_toezichthouder b = .deken := by cases b <;> decide

/-! ## Overtredingen (art. 15 en 16) -/

/-- De voorschriften waarop een sanctie van deze wet staat. -/
@[artikel "15" 1, artikel "16" 1]
inductive Overtreding where
  /-- Werken zonder registratie. -/
  | art4
  | art11
  | art12
  /-- `krachtens`: een nadere regel volgens art. 13 lid 7, en niet art. 13 zelf. -/
  | art13 (krachtens : Bool)
  /-- Niet meewerken met de toezichthouder. -/
  | awb5_20
  deriving DecidableEq, Repr

/-- Art. 15 lid 1: waarvoor een last onder dwangsom kan. -/
@[artikel "15" 1]
def art15_dwangsomMogelijk : Overtreding → Bool
  | .art4 | .art11 | .art12 | .art13 _ => true
  | .awb5_20 => false

/-- Art. 16 lid 1: waarvoor een bestuurlijke boete kan. -/
@[artikel "16" 1]
def art16_lid1_boeteMogelijk : Overtreding → Bool
  | .art11 | .art12 | .art13 _ | .awb5_20 => true
  | .art4 => false

/-- **De zwaarste overtreding kent geen bestuurlijke boete.** Werken zonder registratie is een strafbaar feit; de minister kan alleen een dwangsom opleggen.
Bij niet meewerken is het omgekeerd: wel een boete, en een last alleen volgens art. 5:20 lid 3 Awb zelf. -/
theorem art16_nietVoorArt4 : art16_lid1_boeteMogelijk .art4 = false ∧ art15_dwangsomMogelijk .art4 = true ∧
    art16_lid1_boeteMogelijk .awb5_20 = true ∧ art15_dwangsomMogelijk .awb5_20 = false ∧ Awb.art5_20_lid3_lastMogelijk true true false = true := by decide

/-! ## De hoogte van de boete (art. 16 lid 3 en 4) -/

/-- Art. 16 lid 3: de boetecategorie, letterlijk. Onder c noemt alleen "het bepaalde krachtens artikel 13". -/
@[artikel "16" 3]
def art16_lid3_categorie : Overtreding → Option Boetecategorie
  | .art11 => some .eerste
  | .art12 | .awb5_20 => some .tweede
  | .art13 true => some .derde
  | .art13 false | .art4 => none

/-- **Bevinding: voor een overtreding van art. 13 zelf ontbreekt een maximum.** Lid 1 staat een boete toe bij overtreding van "het bepaalde bij of krachtens"
art. 13, maar lid 3 onder c noemt alleen "krachtens". Wie bijvoorbeeld geen klachtenregeling heeft (art. 13 lid 5), kan volgens lid 1 een boete krijgen, maar de
wet zegt niet hoe hoog. Het is de enige beboetbare overtreding waarbij dat zo is. -/
theorem art16_lid3_gatArt13 (o : Overtreding) : (art16_lid1_boeteMogelijk o = true ∧ art16_lid3_categorie o = none) ↔ o = .art13 false := by
  cases o with
  | art13 k => cases k <;> decide
  | _ => decide

/-- Wat de boete kan verhogen (art. 16 lid 4). -/
@[artikel "16" 4]
structure Boeteverhoging where
  /-- Art. 23 lid 7, eerste zin, en 8 Sr: een rechtspersoon, of een vennootschap, maatschap, rederij of doelvermogen. -/
  rechtspersoon : Bool := false
  /-- De categorie laat een passende bestraffing toe. -/
  passend : Bool := true
  /-- Art. 6 lid 1, laatste zin, WED: de waarde van de goederen waarmee of waarvoor de overtreding is begaan, in euro. -/
  waardeGoederen : Nat := 0
  deriving DecidableEq, Repr

/-- De categorie na de verhogingen van art. 16 lid 4. De tweede zin van art. 23 lid 7 Sr, over tien procent van de omzet, geldt niet; hij speelt ook niet, want de
zesde categorie wordt niet gehaald. -/
@[artikel "16" 4]
def art16_lid4_categorie (c : Boetecategorie) (v : Boeteverhoging) : Boetecategorie :=
  let c1 := WetEconomischeDelicten.art6_lid1_boete ⟨.hechtenis, 0, c⟩ v.waardeGoederen
  if v.rechtspersoon && !v.passend then c1.volgende.getD c1 else c1

/-- Art. 16 lid 3 en 4: de hoogste boete in euro, of `none` als er geen boete kan of geen maximum is. -/
@[artikel "16" 3, artikel "16" 4]
def art16_maximum (o : Overtreding) (v : Boeteverhoging := {}) : Option Nat := (art16_lid3_categorie o).map fun c => art23_lid4_bedrag (art16_lid4_categorie c v)

/-- **De bedragen in 2026**: € 550 voor de naam of contactgegevens, € 5.500 voor personeel zonder verklaring of voor niet meewerken, en € 11.000 voor de
kwaliteitsregels. Een bv kan voor die laatste € 27.500 krijgen. -/
theorem art16_bedragen : art16_maximum .art11 = some 550 ∧ art16_maximum .art12 = some 5500 ∧ art16_maximum .awb5_20 = some 5500 ∧
    art16_maximum (.art13 true) = some 11000 ∧ art16_maximum (.art13 true) { rechtspersoon := true, passend := false } = some 27500 := by decide +kernel

/-- Zonder dure goederen is het maximum voor een rechtspersoon precies dat van art. 23 lid 7 Sr. -/
theorem art16_alsArt23 (o : Overtreding) (p : Bool) (c : Boetecategorie) (h : art16_lid3_categorie o = some c) :
    art16_maximum o { rechtspersoon := true, passend := p } = some (WetboekVanStrafrecht.art23_lid7_maximum c p 0) := by
  simp only [art16_maximum, h, Option.map_some]
  cases c <;> cases p <;> decide +kernel

/-- **Elke boete van deze wet volgt de zware procedure** van de Awb, met een rapport en een zienswijze: het laagste maximum, € 550, ligt al boven € 340. -/
theorem art16_zwareProcedure (o : Overtreding) (v : Boeteverhoging) (m : Nat) (h : art16_maximum o v = some m) : Awb.art5_53_geldt m = true := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases art16_lid4_categorie c v <;> decide +kernel

/-! ## Uitstel van de boete (art. 16 lid 5) -/

/-- Tot wanneer de boete niet hoeft te worden betaald. -/
@[artikel "16" 5]
inductive Uitstel where
  | geen
  /-- Onder a: tot na de bezwaartermijn of de beslissing op bezwaar. -/
  | totNaBezwaar
  /-- Onder b: tot na de beroepstermijn of de uitspraak in beroep. -/
  | totNaBeroep
  deriving DecidableEq, Repr

/-- Art. 16 lid 5, letterlijk: de derde en vierde categorie. -/
@[artikel "16" 5]
def art16_lid5_uitstel : Boetecategorie → Uitstel
  | .derde => .totNaBezwaar
  | .vierde => .totNaBeroep
  | _ => .geen

/-- **Alleen wie een boete voor art. 13 krijgt, kan met betalen wachten.** Bij de lichtere boetes schorst bezwaar niet, tenzij de categorie wordt verhoogd. De vierde
categorie staat niet in lid 3: die wordt alleen via lid 4 bereikt. -/
theorem art16_lid5_wanneer (o : Overtreding) (c : Boetecategorie) (h : art16_lid3_categorie o = some c) :
    (art16_lid5_uitstel c ≠ .geen ↔ o = .art13 true) ∧ c ≠ .vierde := by
  cases o with
  | art13 k => cases k <;> simp_all [art16_lid3_categorie] <;> subst h <;> decide
  | _ => simp_all [art16_lid3_categorie] <;> subst h <;> decide

/-- **Bevinding: de zwaarste boete heeft geen uitstel.** Gaat het om dure goederen én om een rechtspersoon, dan komt een boete voor art. 13 twee categorieën hoger
uit, in de vijfde (€ 110.000). Lid 5 noemt die niet, zodat juist die boete meteen moet worden betaald. -/
theorem art16_lid5_vijfde : let v : Boeteverhoging := ⟨true, false, 2751⟩
    art16_lid4_categorie .derde v = .vijfde ∧ art16_maximum (.art13 true) v = some 110000 ∧ art16_lid5_uitstel (art16_lid4_categorie .derde v) = .geen := by
  decide +kernel

/-! ## Niet meewerken is geen misdrijf (art. 16 lid 6) -/

/-- Art. 16 lid 6: art. 184 Sr geldt niet voor de overtreding van art. 5:20 lid 1 Awb; de boete komt ervoor in de plaats. -/
@[artikel "16" 6]
def art16_lid6_strafbaarVolgensArt184 (b : WetboekVanStrafrecht.Bevelsweigering) (overtredingAwb5_20 : Bool) : Bool := b.vervuld && !overtredingAwb5_20

/-- **Wie een toezichthouder op incasso weigert te helpen, krijgt een boete en geen strafzaak.** Zonder lid 6 zou dezelfde weigering een misdrijf zijn. -/
theorem art16_lid6_geenMisdrijf : let b : WetboekVanStrafrecht.Bevelsweigering := { opzet := true, bevelKrachtensWet := true, nietOpgevolgd := true, door := .ambtenaar }
    b.vervuld = true ∧ art16_lid6_strafbaarVolgensArt184 b true = false ∧ art16_lid1_boeteMogelijk .awb5_20 = true := by decide

end Wetgeving.WetKwaliteitIncassodienstverlening
