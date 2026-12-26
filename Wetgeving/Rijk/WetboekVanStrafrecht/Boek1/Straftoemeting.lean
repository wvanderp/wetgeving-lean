import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Taakstraf
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Geldsancties

/-!
# Wetboek van Strafrecht, Boek 1, titel II: voorwaarden, taakstraf, geldboete en aftrek (art. 9a–27)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Duur in dagen, tenzij anders vermeld; `maand` en `jaar` staan in `Boek1/Straffen.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Art. 9a: de rechter kan geen straf of maatregel opleggen als hij dat raadzaam acht. Vier omstandigheden kunnen dat
dragen; één is genoeg. -/
@[artikel "9a"]
def art9a_geenStraf (raadzaam geringeErnst persoonlijkheidDader omstandighedenFeit omstandighedenNadien : Bool) : Bool :=
  raadzaam && (geringeErnst || persoonlijkheidDader || omstandighedenFeit || omstandighedenNadien)

/-! ## Art. 14a–14e: de voorwaardelijke straf -/

/-- Een opgelegde straf, voor zover art. 14a daarnaar kijkt. -/
inductive OpgelegdeStraf where
  | levenslang
  | gevangenisstraf (dagen : Nat)
  | hechtenis (dagen : Nat)
  | taakstraf (uren : Nat)
  | geldboete (euro : Nat)
  /-- Vervangende hechtenis: niet vatbaar voor een voorwaardelijk deel. -/
  | vervangendeHechtenis (dagen : Nat)
  /-- Een bijkomende straf (lid 3). -/
  | bijkomend
  deriving DecidableEq, Repr

/-- Hoe groot het voorwaardelijke deel mag zijn. -/
inductive VoorwaardelijkDeel where
  | nietMogelijk
  /-- Een gedeelte van hoogstens zoveel dagen. -/
  | hoogstens (dagen : Nat)
  | geheel
  deriving DecidableEq, Repr

/-- Art. 14a: het deel dat de rechter voorwaardelijk kan opleggen. -/
@[artikel "14a" 1, artikel "14a" 2, artikel "14a" 3]
def art14a_voorwaardelijk : OpgelegdeStraf → VoorwaardelijkDeel
  | .gevangenisstraf d =>
      if d ≤ jaar 2 then .geheel else if d ≤ jaar 4 then .hoogstens (jaar 2) else .nietMogelijk
  | .hechtenis _ | .taakstraf _ | .geldboete _ | .bijkomend => .geheel
  | .levenslang | .vervangendeHechtenis _ => .nietMogelijk

/-- **Boven vier jaar vervalt de voorwaardelijke straf helemaal.** Bij vier jaar kan de rechter twee jaar voorwaardelijk
opleggen, bij een dag meer niets. -/
theorem art14a_grens :
    art14a_voorwaardelijk (.gevangenisstraf (jaar 4)) = .hoogstens (jaar 2) ∧
    art14a_voorwaardelijk (.gevangenisstraf (jaar 4 + 1)) = .nietMogelijk := by decide

/-- Een misdrijf waarvoor de rechter vreest dat de veroordeelde het opnieuw begaat (art. 14b lid 2 en 14e). -/
@[artikel "14b" 2, artikel "14e"]
structure VerwachtMisdrijf where
  artikel : Artikelnr
  /-- Gericht tegen, of gevaarlijk voor, de onaantastbaarheid van het lichaam van personen. -/
  tegenLichaam : Bool
  /-- Er moet ernstig rekening mee worden gehouden. -/
  ernstigGevaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 14b lid 2: de proeftijd in dagen is hoogstens drie jaar, en tien jaar bij ernstig gevaar voor een nieuw misdrijf tegen het lichaam
van personen. "Voor de toepassing van dit artikel" telt beeldmateriaal van seksueel misbruik van kinderen (art. 252) als zo'n misdrijf. -/
@[artikel "14b" 1, artikel "14b" 2]
def art14b_proeftijdMaximum (m : VerwachtMisdrijf) : Nat :=
  if m.ernstigGevaar && (m.tegenLichaam || m.artikel == sr!"252") then jaar 10 else jaar 3

/-- Art. 14c lid 2: de bijzondere voorwaarden 1° tot en met 14°. Art. 77z kent dezelfde voor jeugdigen, met onderwijs
erbij. -/
@[artikel "14c" 2]
inductive BijzondereVoorwaarde where
  /-- 1° -/ | schadevergoeding
  /-- 2° -/ | schadeherstel
  /-- 3° -/ | waarborgsom (euro : Nat)
  /-- 4°: aan het schadefonds of een instelling voor slachtoffers. -/ | stortingFonds (euro : Nat)
  /-- 5° -/ | contactverbod
  /-- 6° -/ | locatieverbod
  /-- 7° -/ | locatiegebod
  /-- 8° -/ | meldplicht
  /-- 9° -/ | middelenverbod
  /-- 10° -/ | opnemingZorginstelling
  /-- 11° -/ | behandeling
  /-- 12° -/ | begeleidWonen
  /-- 13° -/ | gedragsinterventie
  /-- 14°: andere voorwaarden over het gedrag. -/ | anderGedrag
  deriving DecidableEq, Repr

/-- Art. 14c lid 2 onder 3° en 4° en lid 5: de grens aan een bedrag. De waarborgsom vult hoogstens aan tot het maximum
van de boete, de storting is hoogstens dat maximum, en beide zijn ten minste het minimum van art. 23 lid 2. -/
@[artikel "14c" 2, artikel "14c" 5]
def BijzondereVoorwaarde.bedragToegestaan (maximumBoete opgelegdeBoete : Nat) : BijzondereVoorwaarde → Bool
  | .waarborgsom e => decide (art23_lid2_minimum ≤ e) && decide (e ≤ maximumBoete - opgelegdeBoete)
  | .stortingFonds e => decide (art23_lid2_minimum ≤ e) && decide (e ≤ maximumBoete)
  | _ => true

/-- Boete en storting samen kunnen hoger zijn dan de maximale boete; boete en waarborgsom niet. -/
theorem art14c_somWaarborgsom (m o e : Nat) (ho : o ≤ m)
    (h : (BijzondereVoorwaarde.waarborgsom e).bedragToegestaan m o = true) : o + e ≤ m := by
  simp [BijzondereVoorwaarde.bedragToegestaan] at h
  omega

example : (BijzondereVoorwaarde.stortingFonds 515).bedragToegestaan 515 515 = true := by decide

/-- Wat van een veroordeelde met een voorwaardelijke straf bekend is. -/
structure Proeftijdgedrag where
  /-- Lid 1: een strafbaar feit voor het einde van de proeftijd. -/
  nieuwStrafbaarFeit : Bool := false
  /-- Per gestelde bijzondere voorwaarde: is zij nageleefd? -/
  nageleefd : List (BijzondereVoorwaarde × Bool) := []
  /-- Lid 3 onder a: hij werkt mee aan identificatie. -/
  werktMeeIdentificatie : Bool := true
  /-- Lid 3 onder b: hij werkt mee aan het reclasseringstoezicht, ook aan huisbezoek. -/
  werktMeeToezicht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 14c lid 1–3: heeft de veroordeelde alle voorwaarden nageleefd? De plichten van lid 3 gelden van rechtswege, maar
alleen als er een bijzondere voorwaarde is gesteld. -/
@[artikel "14c" 1, artikel "14c" 2, artikel "14c" 3]
def Proeftijdgedrag.voldoet (p : Proeftijdgedrag) : Bool :=
  !p.nieuwStrafbaarFeit && p.nageleefd.all (·.2) &&
    (p.nageleefd.isEmpty || (p.werktMeeIdentificatie && p.werktMeeToezicht))

/-- Zonder bijzondere voorwaarde schendt wie de reclassering niet ontvangt, geen voorwaarde. -/
example : Proeftijdgedrag.voldoet { werktMeeToezicht := false } = true ∧
    Proeftijdgedrag.voldoet { nageleefd := [(.meldplicht, true)], werktMeeToezicht := false } = false := by decide

/-- Art. 14c lid 4, 6 en 7: wat de rechter erbij kan doen. Elektronisch toezicht vraagt een bijzondere voorwaarde;
toezicht door de reclassering en wijzigen tijdens de proeftijd kan altijd. -/
@[artikel "14c" 4, artikel "14c" 6, artikel "14c" 7]
inductive Voorwaardemaatregel where
  | elektronischToezicht
  | reclasseringstoezicht
  | wijzigen
  deriving DecidableEq, Repr

@[artikel "14c" 4, artikel "14c" 6, artikel "14c" 7, inherit_doc Voorwaardemaatregel]
def Voorwaardemaatregel.mogelijk (bijzondereVoorwaardeGesteld binnenProeftijdOfSchorsing : Bool) :
    Voorwaardemaatregel → Bool
  | .elektronischToezicht => bijzondereVoorwaardeGesteld
  | .reclasseringstoezicht => true
  | .wijzigen => binnenProeftijdOfSchorsing

/-- Art. 14e: voorwaarden en toezicht zijn dadelijk uitvoerbaar als ernstig rekening moet worden gehouden met een nieuw
misdrijf tegen het lichaam van personen. -/
@[artikel "14e"]
def art14e_dadelijkUitvoerbaar (m : VerwachtMisdrijf) : Bool := m.ernstigGevaar && m.tegenLichaam

/-- Wat dadelijk uitvoerbaar kan zijn, kan ook een proeftijd van tien jaar krijgen. -/
theorem art14e_geeftLangeProeftijd (m : VerwachtMisdrijf) (h : art14e_dadelijkUitvoerbaar m = true) :
    art14b_proeftijdMaximum m = jaar 10 := by
  simp only [art14e_dadelijkUitvoerbaar, Bool.and_eq_true] at h
  simp [art14b_proeftijdMaximum, h.1, h.2]

/-- **Een verzamelaar van kindermisbruikbeelden kan tien jaar proeftijd krijgen, maar zijn voorwaarden wachten op het hoger beroep.** De
gelijkstelling in art. 14b lid 2 geldt alleen "voor de toepassing van dit artikel"; art. 14e heeft haar niet. -/
theorem art14e_zonder252 : let m : VerwachtMisdrijf := { artikel := sr!"252", tegenLichaam := false }
    art14b_proeftijdMaximum m = jaar 10 ∧ art14e_dadelijkUitvoerbaar m = false := by decide

/-! ## Art. 21 en 22b–22d: duur en taakstraf -/

/-- Art. 21: een vrijheidsstraf wordt uitgedrukt in hele dagen, weken, maanden of jaren. -/
@[artikel "21"]
inductive Straftijd where
  | dagen (n : Nat)
  | weken (n : Nat)
  | maanden (n : Nat)
  | jaren (n : Nat)
  deriving DecidableEq, Repr

/-- Een straftijd in dagen, met de maand van art. 88. -/
@[artikel "21", artikel "88"]
def Straftijd.inDagen : Straftijd → Nat
  | .dagen n => n
  | .weken n => 7 * n
  | .maanden n => maand n
  | .jaren n => jaar n

/-- Art. 22b lid 1 onder b: misdrijven waarvoor nooit alleen een taakstraf volgt: wederspannigheid met letsel, beeldmateriaal van seksueel
misbruik van kinderen en het bijwonen van een voorstelling daarmee. -/
@[artikel "22b" 1]
def art22b_lid1_b : Opsomming := srs!"181, 252, 253"

/-- Een veroordeling waarvoor de rechter een taakstraf overweegt. -/
structure TaakstrafFeiten where
  artikel : Artikelnr
  straf : Strafbedreiging
  /-- Lid 1 onder a: het feit had een ernstige inbreuk op de lichamelijke integriteit van het slachtoffer tot gevolg. -/
  ernstigeInbreukLichaam : Bool := false
  /-- Lid 2 onder 1°: in de vijf jaar voor het feit kreeg hij een taakstraf voor een soortgelijk misdrijf. -/
  eerdereTaakstrafSoortgelijk : Bool := false
  /-- Lid 2 onder 2°: die taakstraf is verricht. -/
  verricht : Bool := false
  /-- Lid 2 onder 2°: hoe die taakstraf misliep; dan kan vervangende hechtenis zijn bevolen (art. 6:3:3 Wetboek van Strafvordering). -/
  mislukt : Option WetboekVanStrafvordering.MislukteTaakstraf := none
  /-- Lid 3: ernaast komt een onvoorwaardelijke vrijheidsstraf of vrijheidsbenemende maatregel. -/
  naastVrijheidsbeneming : Bool := false
  deriving DecidableEq, Repr

/-- Art. 22b lid 2 onder 2°: de eerdere taakstraf is verricht, of omgezet in vervangende hechtenis. -/
@[artikel "22b" 2]
def TaakstrafFeiten.verrichtOfOmgezet (f : TaakstrafFeiten) : Bool := f.verricht || f.mislukt.any (·.omgezet)

/-- Art. 22b: mag een taakstraf worden opgelegd? -/
@[artikel "22b" 1, artikel "22b" 2, artikel "22b" 3]
def art22b_taakstrafToegestaan (f : TaakstrafFeiten) : Bool :=
  f.naastVrijheidsbeneming ||
    !((f.straf.jarenOfMeer 6 && f.ernstigeInbreukLichaam) || art22b_lid1_b.bevat f.artikel ||
      (f.eerdereTaakstrafSoortgelijk && f.verrichtOfOmgezet))

/-- **Wie buiten zijn schuld niet aan zijn vorige taakstraf toekwam, houdt er een nieuwe mee open.** Zet het openbaar ministerie de straf niet
om omdat dat zeer onbillijk zou zijn, dan geldt de uitsluiting van lid 2 niet. -/
theorem art22b_nietOmgezet (f : TaakstrafFeiten) (m : WetboekVanStrafvordering.MislukteTaakstraf) (hm : f.mislukt = some m)
    (ho : m.onbillijk = true) (hv : f.verricht = false) : f.verrichtOfOmgezet = false := by
  simp [TaakstrafFeiten.verrichtOfOmgezet, hm, hv, WetboekVanStrafvordering.MislukteTaakstraf.omgezet, ho]

/-- Art. 22c: een taakstraf is onbetaalde arbeid van hoogstens 240 uren. Het vonnis vermeldt het aantal uren. -/
@[artikel "22c" 1, artikel "22c" 2]
def art22c_urenToegestaan (uren : Nat) : Bool := decide (uren ≤ 240)

/-- Art. 22d lid 3: de langste vervangende hechtenis in dagen bij een taakstraf: een dag per twee uren, hoogstens vier
maanden en minstens een dag. -/
@[artikel "22d" 1, artikel "22d" 2, artikel "22d" 3]
def art22d_vervangendMaximum (uren : Nat) : Nat := max 1 (min (uren / 2) (maand 4))

/-- **De twee grenzen van art. 22d vallen samen.** Bij de langste taakstraf van 240 uren geeft een dag per twee uren
precies vier maanden van dertig dagen. De grens van vier maanden voegt daardoor niets toe. -/
theorem art22d_maximumOverbodig (uren : Nat) (h : art22c_urenToegestaan uren = true) : uren / 2 ≤ maand 4 := by
  simp only [art22c_urenToegestaan, decide_eq_true_eq] at h
  simp only [maand]
  omega

/-! ## Art. 23–24c: geldboete -/

/-- Wie een boete krijgt. -/
inductive Boetling where
  | natuurlijkPersoon
  | rechtspersoon
  /-- Lid 8: vennootschap zonder rechtspersoonlijkheid, maatschap, rederij of doelvermogen. -/
  | gelijkgesteld
  deriving DecidableEq, Repr

/-- Art. 23 lid 7 en 8: het hoogste boetebedrag. Alleen voor een rechtspersoon, en wie daarmee gelijk is gesteld, kan de
naast hogere categorie gelden. -/
@[artikel "23" 7, artikel "23" 8]
def art23_boeteMaximum (b : Boetling) (c : Boetecategorie) (passend : Bool) (jaaromzet : Nat := 0) : Nat :=
  match b with
  | .natuurlijkPersoon => art23_lid4_bedrag c
  | _ => art23_lid7_maximum c passend jaaromzet

/-- Art. 23 lid 1: betaald is op tijd als het binnen de termijn van de minister gebeurt. -/
@[artikel "23" 1]
def art23_lid1_tijdig (termijnDagen betaaldNaDagen : Nat) : Bool := decide (betaaldNaDagen ≤ termijnDagen)

/-- Art. 24: de rechter let op de draagkracht. Of de boete iemand onevenredig treft, is een oordeel. -/
@[artikel "24"]
def art24_passend (passendeBestraffing onevenredigGetroffen : Bool) : Bool := passendeBestraffing && !onevenredigGetroffen

/-- Betaling in gedeelten (art. 24a): de gedeelten in euro's, en de termijn na elke vorige betaling, in dagen. -/
@[artikel "24a"]
structure Termijnbetaling where
  gedeelten : List Nat
  termijnen : List Nat
  /-- Opgelegd bij strafbeschikking in plaats van bij uitspraak. -/
  strafbeschikking : Bool := false
  deriving DecidableEq, Repr

/-- Art. 24a: is betaling in deze gedeelten toegestaan? Samen ten minste € 225, elk deel ten minste € 45, termijnen van
een tot drie maanden, en samen hoogstens twee jaar (bij een strafbeschikking een jaar). Er is een termijn voor elk
gedeelte na het eerste. -/
@[artikel "24a" 1, artikel "24a" 2, artikel "24a" 3]
def Termijnbetaling.toegestaan (t : Termijnbetaling) : Bool :=
  decide (225 ≤ t.gedeelten.sum) && t.gedeelten.all (fun e => decide (45 ≤ e)) &&
    t.termijnen.length + 1 == t.gedeelten.length &&
    t.termijnen.all (fun d => decide (maand 1 ≤ d) && decide (d ≤ maand 3)) &&
    decide (t.termijnen.sum ≤ if t.strafbeschikking then jaar 1 else jaar 2)

example : ({ gedeelten := [75, 75, 75], termijnen := [30, 60] } : Termijnbetaling).toegestaan = true ∧
    ({ gedeelten := [195, 30], termijnen := [30] } : Termijnbetaling).toegestaan = false := by decide

/-- Art. 24c lid 3: de langste vervangende hechtenis in dagen bij een boete: een dag per volle € 25, hoogstens een jaar en
minstens een dag. Voor een rechtspersoon, en wie art. 51 lid 3 daarmee gelijkstelt, blijft het bevel achterwege. -/
@[artikel "24c" 1, artikel "24c" 2, artikel "24c" 3]
def art24c_vervangendMaximum (b : Boetling) (boete : Nat) : Option Nat :=
  match b with
  | .natuurlijkPersoon => some (max 1 (min (boete / 25) (jaar 1)))
  | _ => none

/-- **Boven € 9.000 weegt de boete niet meer door in de vervangende hechtenis.** Een boete van de derde categorie
(€ 11.000) en een van de zesde (€ 1.100.000) geven allebei hoogstens een jaar. -/
theorem art24c_plafond (boete : Nat) (h : 9000 ≤ boete) :
    art24c_vervangendMaximum .natuurlijkPersoon boete = some (jaar 1) := by
  have : jaar 1 = 360 := by decide
  simp only [art24c_vervangendMaximum, this, Option.some.injEq]
  omega

/-! ## Art. 27: aftrek van voorarrest -/

/-- Waar iemand vastzat voordat de straf werd uitgevoerd (art. 27 lid 1). -/
@[artikel "27" 1]
inductive Voorarrest where
  | verzekering
  | voorlopigeHechtenis
  /-- Gijzeling; alleen die op grond van art. 6:6:25 Wetboek van Strafvordering telt. -/
  | gijzeling (grond : WetboekVanStrafvordering.Gijzelingsgrond)
  /-- Psychiatrisch ziekenhuis of kliniek, op bevel tot observatie. -/
  | observatie
  /-- In het buitenland, na een Nederlands verzoek om uitlevering of overlevering. -/
  | detentieBuitenland
  /-- Andere vrijheidsbeneming; die telt niet mee. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 27 lid 1: hoort deze vrijheidsbeneming bij het voorarrest? Gijzeling bij een boete uit een strafbeschikking of bij ontneming wel
(art. 6:6:25 Wetboek van Strafvordering), gijzeling bij de schadevergoedingsmaatregel (art. 6:4:20) niet. -/
@[artikel "27" 1]
def Voorarrest.telt : Voorarrest → Bool
  | .anders => false
  | .gijzeling (.schadevergoeding _) => false
  | _ => true

/-- Hoe de rechter het voorarrest verrekent. -/
inductive Aftrek where
  | verplicht
  /-- Bij een geldboete kan de rechter aftrek bevelen (lid 3). -/
  | facultatief
  | geen
  deriving DecidableEq, Repr

/-- Art. 27 lid 1 en 3: moet het voorarrest worden afgetrokken? Tijd die al op een andere vrijheidsstraf in mindering
kwam, telt niet nog eens. Bij levenslang valt er niets af te trekken. -/
@[artikel "27" 1, artikel "27" 3]
def art27_aftrek (v : Voorarrest) (straf : OpgelegdeStraf) (alElders : Bool := false) : Aftrek :=
  if !v.telt || alElders then .geen
  else match straf with
    | .gevangenisstraf _ | .hechtenis _ | .taakstraf _ => .verplicht
    | .geldboete _ => .facultatief
    | _ => .geen

/-- **Gijzeling voor een schuld aan het slachtoffer gaat nooit van de straf af**, gijzeling voor een schuld aan de staat wel. -/
theorem art27_gijzeling (n : Nat) (s : OpgelegdeStraf) :
    art27_aftrek (.gijzeling (.schadevergoeding n)) s = .geen ∧ art27_aftrek (.gijzeling (.ontneming n)) (.hechtenis 30) = .verplicht := by
  simp [art27_aftrek, Voorarrest.telt]

/-- Art. 27 lid 2: de dagen die tellen. De eerste dag van de verzekering is een volle dag, de laatste telt niet. `begin`
en `eind` zijn dagnummers. -/
@[artikel "27" 2]
def art27_lid2_dagen (begin_ eind : Nat) : Nat := eind - begin_

/-- Wie op dezelfde dag wordt vrijgelaten, krijgt volgens lid 2 geen dag aftrek: de eerste dag is ook de laatste. -/
theorem art27_lid2_zelfdeDag (d : Nat) : art27_lid2_dagen d d = 0 := by simp [art27_lid2_dagen]

/-- Art. 27 lid 4: bij gelijktijdige vervolging telt ook voorarrest voor een ander feit dan waarvoor wordt
veroordeeld. -/
@[artikel "27" 4]
def art27_lid4_anderFeit (zelfdeFeit gelijktijdigVervolgd : Bool) : Bool := zelfdeFeit || gelijktijdigVervolgd

/-- Art. 27 lid 1: wat er na aftrek overblijft. -/
@[artikel "27" 1]
def art27_restant (strafDagen voorarrestDagen : Nat) : Nat := strafDagen - voorarrestDagen

end Wetgeving.WetboekVanStrafrecht
