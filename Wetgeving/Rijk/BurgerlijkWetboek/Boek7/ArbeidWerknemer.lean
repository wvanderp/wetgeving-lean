import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorPersonen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.VerhaalWerkgever
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidReintegratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidVeiligheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.Dwangsom

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 7: verplichtingen van de werknemer (art. 7:659–7:661)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen.

**Lezingen.**
1. *Niet toegelaten (7:659 lid 2).* Alleen de dwangsom en de gijzeling vallen weg; de rechter kan de werknemer wel zonder dwangmiddel tot werken veroordelen. Andere lezing: wie nakoming met een dwangsom vordert, krijgt ook de veroordeling zelf niet.
2. *Gijzeling (7:659 lid 2).* De lijfsdwang van art. 585 Rv. Dat artikel gebruikt het oude woord niet meer.
3. *Binnen de grenzen (7:660).* Een voorschrift moet binnen de wet én binnen de overeenkomst blijven. Andere lezing van "of": één van de twee is genoeg.
4. *Door of namens de werkgever (7:660a).* Lid 1 noemt alleen de werkgever en de deskundige die hij aanwijst. Wie namens de werkgever spreekt, geldt als de werkgever zelf.
5. *Uit de omstandigheden volgt anders (7:661 lid 1).* De omstandigheden kunnen de werknemer ook zonder opzet iets laten dragen, en hem met opzet of bewuste roekeloosheid juist minder. Andere lezing: zij kunnen alleen de hoofdregel doorbreken.
6. *Voor zover verzekerd (7:661 lid 2).* Een schriftelijk beding dat verder gaat dan de verzekering, kan de werknemer vernietigen voor het deel dat daarboven ligt. Een collectieve arbeidsovereenkomst is hier geen schriftelijke overeenkomst (zie `ArbeidAfwijken.lean`).
   De wet noemt geen gevolg; omdat lid 2 de werknemer beschermt, is het beding vernietigbaar (art. 3:40 lid 2). Andere lezing van "slechts mogelijk": het is nietig.
7. *Schade van een derde buiten het werk (7:661 lid 1).* Is de schade niet "bij de uitvoering van de overeenkomst" toegebracht, maar zijn werkgever en werknemer allebei jegens de derde aansprakelijk, dan geldt tussen hen nog art. 6:170 lid 3. Dat lid vraagt alleen dat beiden voor de schade aansprakelijk zijn.
   Andere lezing: het geldt alleen als de werkgever op grond van art. 6:170 lid 1 of 2 aansprakelijk is, en niet bijvoorbeeld uit een contract met de derde.
8. *Aanwijzingen (7:660a lid 1 onder a).* De werknemer volgt elk redelijk voorschrift. Een aanwijzing die volgens art. 7:658a lid 2 redelijkerwijs nodig is, is redelijk, maar een andere kan dat ook zijn. Bij maatregelen ligt het anders: die zijn er alleen "als bedoeld in artikel 658a lid 2", dus als zij nodig zijn.
   Andere lezing: ook een nodige aanwijzing wordt apart op redelijkheid getoetst, bijvoorbeeld op wat zij van de werknemer vraagt.
9. *Maatregelen die niet nodig zijn (7:629 lid 3 onder d).* Dat onderdeel vraagt alleen dat een maatregel erop is gericht hem passende arbeid te laten verrichten, niet dat zij nodig is. Wie een onnodige maatregel weigert, schendt dus art. 7:660a niet, maar kan wel loon verliezen, tenzij hij een deugdelijke grond heeft; dat zij niet nodig is, kan zo'n grond zijn.
   Andere lezingen: onderdeel d bedoelt dezelfde maatregelen als art. 7:660a; of "redelijke" hoort ook bij de maatregelen.

**Invoer.** Of een voorschrift redelijk is, of arbeid van de werknemer kan worden gevergd, of hij met opzet of bewust roekeloos handelde, en wat uit de omstandigheden volgt.
Wat de werkgever bij ziekte moet doen (art. 7:658a), staat in `ArbeidReintegratie.lean`; `Reintegratiestap.vraag` en `Arbeidsaanbod.vraag` maken daaruit wat de werknemer wordt gevraagd. Wat weigeren kost (art. 7:629 lid 3), staat in `ArbeidZiekteloon.lean`; `Herstelvraag.loonverlies` legt het verband.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Zelf werken (art. 7:659) -/

/-- Art. 7:659 lid 1: komt de werknemer zijn plicht tot arbeid na? Hij moet "de arbeid zelf … verrichten" en kan zich alleen "met toestemming van de werkgever door een derde doen vervangen". Zonder die toestemming verzet de verbintenis zich tegen nakoming door een ander (art. 6:30 lid 1). -/
@[artikel "7:659" 1, artikel "6:30" 1]
def art7_659_lid1_nagekomen (zelfVerricht toestemming : Bool) : Bool := zelfVerricht || (art6_30_derdenaanbod (!toestemming) false false).1

/-- **Een werknemer kan zijn broer niet in zijn plaats sturen, tenzij de werkgever het goedvindt.** Bij een opdracht is het andersom: daar mag een ander het werk doen, tenzij de opdracht met het oog op één persoon is verleend (art. 7:404). -/
theorem art7_659_lid1_vervanger (t : Bool) : art7_659_lid1_nagekomen false t = t ∧ art7_659_lid1_nagekomen true t = true ∧
    art7_404_zelfVerrichten false false false = true ∧ art7_404_zelfVerrichten true false false = art7_659_lid1_nagekomen false false := by cases t <;> decide

/-- Waarvan de eiser nakoming vordert (art. 7:659 lid 2). -/
@[artikel "7:659" 2]
inductive Arbeidsverbintenis where
  /-- "de arbeidsverplichting van de werknemer" -/
  | arbeidVerrichten
  /-- Een andere plicht van de werknemer. `geldsom`: hij moet een geldsom betalen, zoals een boete; anders iets anders doen, zoals een laptop teruggeven. -/
  | anderePlichtWerknemer (geldsom : Bool)
  /-- Een plicht van de werkgever. `geldsom`: hij moet een geldsom betalen, zoals loon; anders iets anders doen, zoals de werknemer tot het werk toelaten. -/
  | plichtWerkgever (geldsom : Bool)
  deriving DecidableEq, Repr

/-- Strekt de veroordeling "tot betaling van een geldsom" (art. 611a lid 1 Rv)? Arbeid verrichten is dat niet. -/
@[artikel "7:659" 2]
def Arbeidsverbintenis.totGeldsom : Arbeidsverbintenis → Bool
  | .arbeidVerrichten => false
  | .anderePlichtWerknemer geldsom | .plichtWerkgever geldsom => geldsom

/-- Waarmee de eiser de nakoming kracht wil bijzetten (art. 7:659 lid 2). -/
@[artikel "7:659" 2]
inductive Nakomingsprikkel where
  | geen
  | dwangsom
  | gijzeling
  deriving DecidableEq, Repr

/-- Art. 7:659 lid 2: is de vordering met dit dwangmiddel toegelaten? -/
@[artikel "7:659" 2]
def art7_659_lid2_toegelaten (plicht : Arbeidsverbintenis) (p : Nakomingsprikkel) : Bool := p == .geen || plicht != .arbeidVerrichten

/-- Art. 7:659 lid 2 met 3:296 lid 1 en art. 611a Rv: kan de rechter deze plicht met dit dwangmiddel opleggen? Bij een geldsom kan geen dwangsom (art. 611a lid 1 Rv) en geen gijzeling (art. 585 onder a Rv; de uitkeringen van onderdeel b horen niet bij een arbeidsovereenkomst). `gijzelingMogelijk`: een ander dwangmiddel biedt onvoldoende uitkomst en het belang van de eiser rechtvaardigt gijzeling (art. 587 Rv), en de schuldenaar is niet buiten staat om te voldoen (art. 588 Rv). -/
@[artikel "7:659" 2, artikel "3:296" 1]
def nakomingMetPrikkel (v : Nakomingsvordering) (plicht : Arbeidsverbintenis) (p : Nakomingsprikkel) (gijzelingMogelijk : Bool) : Bool :=
  art3_296_lid1_veroordeling v && art7_659_lid2_toegelaten plicht p && match p with
    | .geen => true
    | .dwangsom => WetboekVanBurgerlijkeRechtsvordering.art611a_kanOpleggen true plicht.totGeldsom
    | .gijzeling => !plicht.totGeldsom && gijzelingMogelijk

vereist WetboekVanBurgerlijkeRechtsvordering art "585" voor nakomingMetPrikkel omdat "art. 7:659 lid 2: gijzeling, nu lijfsdwang, bij een veroordeling tot iets anders dan betaling van geld"
vereist WetboekVanBurgerlijkeRechtsvordering art "587" voor nakomingMetPrikkel omdat "art. 7:659 lid 2: lijfsdwang alleen als een ander dwangmiddel onvoldoende uitkomst biedt"
vereist WetboekVanBurgerlijkeRechtsvordering art "588" voor nakomingMetPrikkel omdat "art. 7:659 lid 2: geen lijfsdwang als de schuldenaar buiten staat is om te voldoen"

/-- **Niemand wordt met een dwangsom of een cel aan het werk gezet.** De rechter kan de werknemer wel tot werken veroordelen. Voor zijn andere plichten en voor die van de werkgever blijft de dwangsom van art. 611a Rv mogelijk, en lijfsdwang als Rv die toelaat, zolang het niet om een geldsom gaat (`art7_659_lid2_geldsom`). -/
theorem art7_659_lid2_geenDwangarbeid (v : Nakomingsvordering) (h : art3_296_lid1_veroordeling v = true) (g : Bool) :
    nakomingMetPrikkel v .arbeidVerrichten .geen g = true ∧ nakomingMetPrikkel v .arbeidVerrichten .dwangsom g = false ∧ nakomingMetPrikkel v .arbeidVerrichten .gijzeling g = false ∧
    nakomingMetPrikkel v (.anderePlichtWerknemer false) .dwangsom g = true ∧ nakomingMetPrikkel v (.plichtWerkgever false) .dwangsom g = true ∧ nakomingMetPrikkel v (.anderePlichtWerknemer false) .gijzeling g = g ∧
    nakomingMetPrikkel { v with verplicht := false } .arbeidVerrichten .geen g = false := by
  cases g <;> simp [nakomingMetPrikkel, h, art7_659_lid2_toegelaten, Arbeidsverbintenis.totGeldsom, WetboekVanBurgerlijkeRechtsvordering.art611a_kanOpleggen] <;> simp [art3_296_lid1_veroordeling, Nakomingsvordering.toewijsbaar, art3_303_komtToe]

/-- **Een werkgever die het loon niet betaalt, krijgt geen dwangsom en gaat niet in gijzeling**: loon is een geldsom. Laat hij de werknemer niet tot het werk toe, dan kan een dwangsom wel. Voor de werknemer die een boete moet betalen of een laptop moet teruggeven, is het net zo. De veroordeling zelf kan altijd. Arbeid verrichten is geen geldsom; daar staat lid 2 zelf in de weg. -/
theorem art7_659_lid2_geldsom (v : Nakomingsvordering) (h : art3_296_lid1_veroordeling v = true) (geldsom g : Bool) :
    nakomingMetPrikkel v (.plichtWerkgever geldsom) .dwangsom g = !geldsom ∧ nakomingMetPrikkel v (.anderePlichtWerknemer geldsom) .dwangsom g = !geldsom ∧
    nakomingMetPrikkel v (.plichtWerkgever geldsom) .gijzeling g = (!geldsom && g) ∧ nakomingMetPrikkel v (.anderePlichtWerknemer geldsom) .gijzeling g = (!geldsom && g) ∧
    nakomingMetPrikkel v (.plichtWerkgever geldsom) .geen g = true ∧ Arbeidsverbintenis.totGeldsom .arbeidVerrichten = false := by
  cases geldsom <;> cases g <;> simp [nakomingMetPrikkel, h, art7_659_lid2_toegelaten, Arbeidsverbintenis.totGeldsom, WetboekVanBurgerlijkeRechtsvordering.art611a_kanOpleggen]

/-! ## Voorschriften (art. 7:660) -/

/-- Waarover een voorschrift gaat (art. 7:660). -/
@[artikel "7:660"]
inductive Voorschriftonderwerp where
  /-- "het verrichten van de arbeid" -/
  | arbeid
  /-- "ter bevordering van de goede orde in de onderneming van de werkgever" -/
  | goedeOrde
  /-- Iets anders, zoals wat de werknemer in zijn vrije tijd doet. -/
  | anders
  deriving DecidableEq, Repr

/-- Wie een voorschrift geeft of een maatregel neemt (art. 7:660 en 7:660a lid 1). -/
@[artikel "7:660", artikel "7:660a" 1]
inductive Voorschriftgever where
  | werkgever
  /-- "namens de werkgever", zoals een chef. -/
  | namensWerkgever
  /-- "een door hem aangewezen deskundige", zoals de bedrijfsarts. -/
  | aangewezenDeskundige
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:660: "door of namens de werkgever". -/
@[artikel "7:660"]
def Voorschriftgever.doorOfNamensWerkgever (g : Voorschriftgever) : Bool := g == .werkgever || g == .namensWerkgever

/-- Een voorschrift aan een werknemer (art. 7:660). -/
@[artikel "7:660"]
structure Werkvoorschrift where
  onderwerp : Voorschriftonderwerp := .arbeid
  gever : Voorschriftgever := .werkgever
  /-- Het gaat de grenzen van algemeen verbindende voorschriften te buiten. -/
  strijdMetWet : Bool := false
  /-- Het gaat de grenzen van de overeenkomst te buiten. -/
  strijdMetOvereenkomst : Bool := false
  /-- Het is "aan hem" gegeven. -/
  aanHem : Bool := true
  /-- "al dan niet tegelijk met andere werknemers" -/
  ookAanAnderen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:660: moet de werknemer zich aan dit voorschrift houden? Of anderen het ook kregen, maakt niet uit. -/
@[artikel "7:660"]
def Werkvoorschrift.bindt (v : Werkvoorschrift) : Bool := v.onderwerp != .anders && v.gever.doorOfNamensWerkgever && !v.strijdMetWet && !v.strijdMetOvereenkomst && v.aanHem

/-- **Wat de chef zegt, geldt, zolang het over het werk of de orde in het bedrijf gaat en binnen de wet en het contract blijft.** Een voorschrift van een klant bindt de werknemer niet, en een regel voor alle collega's bindt hem net zo goed als een regel voor hem alleen. -/
theorem art7_660_grenzen (a : Bool) : let v : Werkvoorschrift := { ookAanAnderen := a }
    v.bindt = true ∧ { v with onderwerp := .goedeOrde, gever := .namensWerkgever }.bindt = true ∧ { v with onderwerp := .anders }.bindt = false ∧ { v with gever := .ander }.bindt = false ∧ { v with gever := .aangewezenDeskundige }.bindt = false ∧
    { v with strijdMetWet := true }.bindt = false ∧ { v with strijdMetOvereenkomst := true }.bindt = false ∧ { v with aanHem := false }.bindt = false := by cases a <;> decide

/-- **Met een voorschrift kan de werkgever het contract niet wijzigen.** Wie voor 32 uur is aangenomen, hoeft er geen 40 te werken, tenzij de werkgever de arbeidsvoorwaarde eerst volgens art. 7:613 kon wijzigen. -/
theorem art7_660_eerstWijzigen (w : EenzijdigeWijziging) : let v (ws : List (EenzijdigeWijziging × Nat)) : Werkvoorschrift := { strijdMetOvereenkomst := art7_613_geldendeVoorwaarde 32 ws != 40 }
    (v []).bindt = false ∧ (v [(w, 40)]).bindt = w.beroepMogelijk := by
  refine ⟨by decide, ?_⟩
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-! ## Meewerken aan herstel (art. 7:660a) -/

/-- Art. 7:660a lid 1 onder a: "door de werkgever of een door hem aangewezen deskundige" (lezing 4). -/
@[artikel "7:660a" 1]
def Voorschriftgever.werkgeverOfDeskundige (g : Voorschriftgever) : Bool := g.doorOfNamensWerkgever || g == .aangewezenDeskundige

/-- Wat van een zieke werknemer wordt gevraagd (art. 7:660a lid 1). -/
@[artikel "7:660a" 1]
inductive Herstelvraag where
  /-- a: gevolg geven aan een voorschrift. -/
  | voorschrift (van : Voorschriftgever) (redelijk : Bool)
  /-- a: meewerken aan een maatregel. `redelijkerwijsNodig`: zij is nodig om hem de eigen of andere passende arbeid te laten verrichten (art. 7:658a lid 2). -/
  | maatregel (van : Voorschriftgever) (redelijkerwijsNodig : Bool)
  /-- b: meewerken aan het plan van aanpak van art. 7:658a lid 3. -/
  | planVanAanpak (stap : Planfase)
  /-- c: arbeid "waartoe de werkgever hem in de gelegenheid stelt" (`gelegenheid`); de andere twee zijn de eisen van art. 7:658a lid 4. -/
  | arbeid (voorKrachtenEnBekwaamheden nietTeVergen gelegenheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:660a: moet de werknemer hieraan voldoen? Alleen als hij door ziekte de bedongen arbeid niet kan verrichten, en aan een plan van aanpak niet meer na de AOW-leeftijd (lid 2). -/
@[artikel "7:660a" 1, artikel "7:660a" 2]
def art7_660a_verplicht (z : Ziektegeval) (q : Herstelvraag) : Bool := z.ziekVoorEigenWerk && match q with
  | .voorschrift van redelijk => van.werkgeverOfDeskundige && redelijk
  | .maatregel van nodig => van.werkgeverOfDeskundige && nodig
  | .planVanAanpak _ => !z.aowLeeftijd
  | .arbeid krachten nietTeVergen gelegenheid => art7_658a_lid4_passend krachten nietTeVergen && gelegenheid

vereist AlgemeneOuderdomswet art "7a" lid 1 voor art7_660a_verplicht omdat "art. 7:660a lid 2: de AOW-leeftijd"

verkeerdeVerwijzing in "7:660a" lid 2, staat AlgemeneOuderdomswet "7" onder "a", bedoeld AlgemeneOuderdomswet "7" lid 1 onder "a", omdat "art. 7 van de Algemene Ouderdomswet heeft twee leden en alleen lid 1 heeft een onderdeel a"

/-- **Een zieke werknemer volgt redelijke voorschriften van de bedrijfsarts en doet passend werk dat hem wordt aangeboden.** Een onredelijk voorschrift, een advies van een buitenstaander en werk boven zijn krachten hoeft hij niet te volgen. -/
theorem art7_660a_lid1_plichten (aow : Bool) : let p := art7_660a_verplicht { ziekVoorEigenWerk := true, aowLeeftijd := aow }
    p (.voorschrift .aangewezenDeskundige true) = true ∧ p (.voorschrift .werkgever true) = true ∧ p (.voorschrift .namensWerkgever true) = true ∧ p (.voorschrift .werkgever false) = false ∧ p (.voorschrift .ander true) = false ∧
    p (.maatregel .aangewezenDeskundige true) = true ∧ p (.maatregel .werkgever false) = false ∧ p (.maatregel .ander true) = false ∧
    p (.arbeid true false true) = true ∧ p (.arbeid true false false) = false ∧ p (.arbeid false false true) = false ∧ p (.arbeid true true true) = false := by cases aow <;> decide

/-- **Na de AOW-leeftijd hoeft de zieke werknemer niet meer aan een plan van aanpak mee te werken, maar passend werk moet hij nog wel doen.** Dat past bij de taak van de werkgever: die zoekt dan ook geen werk meer bij een ander, maar nog wel in het eigen bedrijf (art. 7:658a lid 1). -/
theorem art7_660a_lid2_aow (s : Planfase) : let z (aow : Bool) : Ziektegeval := { ziekVoorEigenWerk := true, eigenWerkUitgesloten := true, geenAnderWerkInBedrijf := true, aowLeeftijd := aow }
    art7_660a_verplicht (z false) (.planVanAanpak s) = true ∧ art7_660a_verplicht (z true) (.planVanAanpak s) = false ∧ art7_660a_verplicht (z true) (.arbeid true false true) = true ∧
    (z false).taak = [.eigenBedrijf, .andereWerkgever] ∧ (z true).taak = [.eigenBedrijf] := by cases s <;> decide

/-- **Wie niet ziek is, heeft deze plichten niet, en dan heeft de werkgever ook geen taak.** De plichten van werknemer en werkgever beginnen bij hetzelfde feit. -/
theorem art7_660a_spiegel (z : Ziektegeval) : ((∀ q, art7_660a_verplicht z q = false) ↔ z.taak = []) := by
  cases h : z.ziekVoorEigenWerk
  · simp [art7_660a_verplicht, Ziektegeval.taak, h]
  · refine ⟨fun f => ?_, fun f => ?_⟩
    · have := f (.voorschrift .werkgever true)
      simp [art7_660a_verplicht, h, Voorschriftgever.werkgeverOfDeskundige, Voorschriftgever.doorOfNamensWerkgever] at this
    · simp [Ziektegeval.taak, h] at f

/-! ### Wat de werkgever moet doen (art. 7:658a) -/

/-- Art. 7:660a lid 1 onder a met 7:658a lid 2: wat de werknemer wordt gevraagd als `van` deze stap zet. `nodig`: wat redelijkerwijs nodig is; zo'n stap moet bij de taak van de werkgever horen (art. 7:658a lid 1). `redelijk`: de aanwijzing is een redelijk voorschrift, ook als zij niet nodig is; voor een maatregel telt dat niet (lezing 8). -/
@[artikel "7:660a" 1, artikel "7:658a" 2]
def Reintegratiestap.vraag (s : Reintegratiestap) (z : Ziektegeval) (nodig : List Reintegratiestap) (redelijk : Bool) (van : Voorschriftgever) : Herstelvraag :=
  let hoort := z.taak.contains s.spoor && nodig.contains s
  match s.soort with
  | .maatregel => .maatregel van hoort
  | .aanwijzing => .voorschrift van (hoort || redelijk)

/-- Art. 7:660a lid 1 onder c met 7:658a lid 4: wat de werknemer met dit aanbod wordt gevraagd. -/
@[artikel "7:660a" 1, artikel "7:658a" 4]
def Arbeidsaanbod.vraag (a : Arbeidsaanbod) (gelegenheid : Bool) : Herstelvraag := .arbeid (a.voorKrachten && a.voorBekwaamheden) a.nietTeVergen gelegenheid

/-- **Aan elke stap die de werkgever volgens art. 7:658a lid 2 moet zetten, moet de werknemer meewerken**: elke nodige stap die bij zijn taak hoort. Schiet de werkgever tekort, dan is er dus ten minste één stap die hij niet op tijd zette en die de werknemer had moeten volgen. -/
theorem art7_660a_en_7_658a_lid2 (z : Ziektegeval) (nodig tijdig : List Reintegratiestap) (redelijk : Bool) (van : Voorschriftgever) (hv : van.werkgeverOfDeskundige = true) :
    (∀ s ∈ nodig, s.spoor ∈ z.taak → art7_660a_verplicht z (s.vraag z nodig redelijk van) = true) ∧
    (art7_658a_lid2_nagekomen z.taak nodig tijdig = false → ∃ s ∈ nodig, s ∉ tijdig ∧ art7_660a_verplicht z (s.vraag z nodig redelijk van) = true) := by
  have elke : ∀ s ∈ nodig, s.spoor ∈ z.taak → art7_660a_verplicht z (s.vraag z nodig redelijk van) = true := by
    intro s hn ht
    have hz : z.ziekVoorEigenWerk = true := by
      cases hz : z.ziekVoorEigenWerk
      · simp [Ziektegeval.taak, hz] at ht
      · rfl
    have hc : nodig.contains s = true := by simpa using hn
    have hk : z.taak.contains s.spoor = true := by simpa using ht
    cases hs : s.soort <;> simp only [Reintegratiestap.vraag, hs, art7_660a_verplicht, hz, hv, hk, hc, Bool.and_self, Bool.true_or]
  refine ⟨elke, fun h => ?_⟩
  simp only [art7_658a_lid2_nagekomen, List.all_eq_false, List.mem_filter] at h
  obtain ⟨s, ⟨hn, ht⟩, hs⟩ := h
  exact ⟨s, hn, by simpa using hs, elke s hn (by simpa using ht)⟩

/-- **Een maatregel die niet nodig is, of meewerken aan werk elders terwijl er in het bedrijf nog werk is, kan de werkgever niet verlangen.** Is in het eigen bedrijf niets meer, dan moet de werknemer wel elders meewerken, maar niet meer na de AOW-leeftijd. Een aanwijzing volgt hij ook als zij niet nodig maar wel redelijk is; van een buitenstaander hoeft hij niets aan te nemen. -/
theorem art7_660a_stappen (soort : Reintegratiesoort) (redelijk : Bool) : let binnen : Reintegratiestap := { soort := soort }; let buiten : Reintegratiestap := { soort := soort, spoor := .andereWerkgever }; let ziek : Ziektegeval := { ziekVoorEigenWerk := true }
    let niets := { ziek with eigenWerkUitgesloten := true, geenAnderWerkInBedrijf := true }; let p (z : Ziektegeval) (s : Reintegratiestap) (van : Voorschriftgever) := art7_660a_verplicht z (s.vraag z [binnen, buiten] redelijk van)
    let anders := soort == .aanwijzing && redelijk
    p ziek binnen .werkgever = true ∧ p ziek { binnen with nummer := 2 } .werkgever = anders ∧ p ziek buiten .werkgever = anders ∧ p niets buiten .aangewezenDeskundige = true ∧ p { niets with aowLeeftijd := true } buiten .werkgever = anders ∧ p ziek binnen .ander = false := by
  cases soort <;> cases redelijk <;> decide

/-- **De werknemer moet aan het plan van aanpak meewerken zolang de werkgever er een moet hebben, en niet langer.** Art. 7:658a lid 3 en 7:660a lid 2 hebben elk hun eigen uitzondering voor de AOW-leeftijd; zij komen op hetzelfde uit. Schiet de werkgever met zijn plan tekort, dan was de werknemer dus tot medewerking verplicht. -/
theorem art7_660a_en_7_658a_lid3 (z : Ziektegeval) (f : Planfase) : art7_660a_verplicht z (.planVanAanpak f) = z.planNodig ∧
    ∀ (plan : Option Reintegratieplan) (weigert : List Planfase), z.planVoldaan plan weigert = false → art7_660a_verplicht z (.planVanAanpak f) = true := by
  have e : art7_660a_verplicht z (.planVanAanpak f) = z.planNodig := by
    cases h : z.ziekVoorEigenWerk <;> simp [art7_660a_verplicht, Ziektegeval.planNodig, Ziektegeval.taak, h]
  refine ⟨e, fun plan weigert h => ?_⟩
  rw [e]
  cases hp : z.planNodig
  · simp [Ziektegeval.planVoldaan, hp] at h
  · rfl

/-- **De zieke werknemer moet passend werk aannemen, ook als hij het loon te laag vindt.** Is het te zwaar of te moeilijk, of wegen zijn lichamelijke, geestelijke of sociale bezwaren te zwaar, dan hoeft het niet. Ook zonder gelegenheid om het te doen, of zonder ziekte, is er geen plicht. -/
theorem art7_660a_en_7_658a_lid4 (z : Ziektegeval) (a : Arbeidsaanbod) (gelegenheid : Bool) : art7_660a_verplicht z (a.vraag gelegenheid) = (z.ziekVoorEigenWerk && a.passend && gelegenheid) ∧
    (let p (k b : Bool) (l : List Bezwaaraard) := art7_660a_verplicht { ziekVoorEigenWerk := true } ((Arbeidsaanbod.mk k b l fun _ => true).vraag true)
     p true true [] = true ∧ p true true [.anders] = true ∧ p true true [.sociaal] = false ∧ p false true [] = false ∧ p true false [] = false) := by
  refine ⟨?_, by decide⟩
  simp [art7_660a_verplicht, Arbeidsaanbod.vraag, Arbeidsaanbod.passend, Bool.and_assoc]

/-! ### Wat weigeren kost (art. 7:629 lid 3) -/

/-- De grond van art. 7:629 lid 3 onder c, d of e waarop het loon vervalt als de werknemer dit weigert. `inStaat`: hij is tot de arbeid in staat (c); `gericht`: het voorschrift of de maatregel moet hem in staat stellen passende arbeid te verrichten (d); `deugdelijkeGrond`: hij heeft een goede reden. Of een maatregel nodig is, telt bij onderdeel d niet (lezing 9). -/
@[artikel "7:660a" 1, artikel "7:629" 3]
def Herstelvraag.loonverlies (q : Herstelvraag) (inStaat gericht deugdelijkeGrond : Bool) : Loonverliesgrond := match q with
  | .voorschrift van redelijk => .voorschriften (van.werkgeverOfDeskundige && redelijk) gericht deugdelijkeGrond
  | .maatregel van _ => .voorschriften van.werkgeverOfDeskundige gericht deugdelijkeGrond
  | .planVanAanpak _ => .planVanAanpak deugdelijkeGrond
  | .arbeid krachten nietTeVergen gelegenheid => .passendeArbeid inStaat krachten nietTeVergen gelegenheid deugdelijkeGrond

/-- **Een zieke werknemer die iets weigert, verliest zijn loon alleen als hij zonder goede reden een plicht van art. 7:660a niet nakomt**, met één uitzondering: een maatregel die op passend werk is gericht maar niet nodig is (lezing 9). Andersom kost niet elke schending loon: een redelijk voorschrift dat niet op passend werk is gericht, staat niet in
art. 7:629 lid 3 onder d. -/
theorem art7_660a_en_7_629_lid3 (z : Ziektegeval) (h : z.ziekVoorEigenWerk = true) (q : Herstelvraag) (inStaat gericht grond : Bool) :
    ((q.loonverlies inStaat gericht grond).vervuld z.aowLeeftijd = true → grond = false ∧ (art7_660a_verplicht z q = true ∨ ∃ van, q = .maatregel van false)) ∧
    (art7_660a_verplicht z q = true → (q.loonverlies true true false).vervuld z.aowLeeftijd = true) ∧
    (let onnodig := Herstelvraag.maatregel .werkgever false
     art7_660a_verplicht z onnodig = false ∧ (onnodig.loonverlies true true false).vervuld z.aowLeeftijd = true ∧ (onnodig.loonverlies true true true).vervuld z.aowLeeftijd = false ∧ (onnodig.loonverlies true false false).vervuld z.aowLeeftijd = false) ∧
    art7_660a_verplicht z (.voorschrift .werkgever true) = true ∧ ((Herstelvraag.voorschrift .werkgever true).loonverlies true false false).vervuld z.aowLeeftijd = false := by
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
  · cases q with
    | maatregel van nodig => cases nodig <;> simp_all [Herstelvraag.loonverlies, Loonverliesgrond.vervuld, art7_660a_verplicht]
    | _ => simp_all [Herstelvraag.loonverlies, Loonverliesgrond.vervuld, art7_660a_verplicht]
  · cases q <;> simp_all [Herstelvraag.loonverlies, Loonverliesgrond.vervuld, art7_660a_verplicht]
  all_goals simp [Herstelvraag.loonverlies, Loonverliesgrond.vervuld, art7_660a_verplicht, h, Voorschriftgever.werkgeverOfDeskundige, Voorschriftgever.doorOfNamensWerkgever]

/-- **Wie van dag 10 tot en met dag 12 passend werk weigert, krijgt over die dagen geen loon, en daarna weer wel.** Met een goede reden houdt hij het. Aan een plan van aanpak hoeft hij na de AOW-leeftijd niet mee te werken, en dat kost dan ook geen loon.
Wie alleen door haar zwangerschap niet kan werken, valt niet onder art. 7:660a, want zij is niet ziek; weigert zij passend werk, dan verliest zij in de lezing van `ArbeidZiekteloon.lean` toch haar loon. -/
theorem art7_660a_loonstop : let z (q : Herstelvraag) (grond : Bool) := { voorbeeldverzuim with verlies := [{ grond := q.loonverlies true true grond, van := 10, totEnMet := 12 }] }; let g (v : Ziekteverzuim) := v.ziektegeval 10 1 none (fun _ => false) false false
    let werk := ({} : Arbeidsaanbod).vraag true; let plan := Herstelvraag.planVanAanpak .evalueren
    art7_660a_verplicht (g (z werk false)) werk = true ∧ [9, 10, 12, 13].map (z werk false).recht = [true, false, false, true] ∧ (z werk true).recht 10 = true ∧
    (z plan false).recht 10 = false ∧ art7_660a_verplicht (g { z plan false with aowOp := some 10 }) plan = false ∧ { z plan false with aowOp := some 10 }.recht 10 = true ∧
    (let zwanger := { z werk false with perioden := [{ van := 1, totEnMet := 50, zonderZiekte := true }] }; art7_660a_verplicht (g zwanger) werk = false ∧ zwanger.recht 9 = true ∧ zwanger.recht 10 = false) := by decide +kernel

/-! ## Schade door de werknemer (art. 7:661) -/

/-- Wie de schade lijdt (art. 7:661 lid 1 en 6:170 lid 3). -/
@[artikel "7:661" 1, artikel "6:170" 3]
inductive Schadelijder where
  | werkgever
  /-- "een derde"; `werkgeverGehouden`: de werkgever moet hem die schade vergoeden; `werknemerAansprakelijk`: de werknemer is ook zelf jegens hem aansprakelijk. -/
  | derde (werkgeverGehouden werknemerAansprakelijk : Bool)
  deriving DecidableEq, Repr

/-- Schade die een werknemer toebrengt (art. 7:661 lid 1). -/
@[artikel "7:661" 1]
structure Werknemersschade where
  /-- Wat hij de werkgever volgens de gewone regels zou moeten betalen, zoals art. 6:74, 6:162 of 6:10, met eigen schuld verrekend, maar zonder art. 7:661 en 6:170 lid 3: die past `teVergoeden` toe. -/
  volgensGewoneRegels : Nat
  /-- "bij de uitvoering van de overeenkomst" -/
  bijUitvoering : Bool := true
  lijder : Schadelijder := .werkgever
  /-- Wat hij verkeerd deed. De schade is daarvan "een gevolg". -/
  fout : Werknemersfout := .onvoorzichtig
  /-- Lid 1, tweede zin: wat hij volgens "de omstandigheden van het geval", mede gelet op de aard van de overeenkomst, moet dragen; `none`: daaruit volgt niets anders. -/
  andersUitOmstandigheden : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:661 lid 1: gaat dit lid over deze schade? -/
@[artikel "7:661" 1]
def Werknemersschade.onderLid1 (s : Werknemersschade) : Bool := s.bijUitvoering && match s.lijder with
  | .werkgever => true
  | .derde werkgeverGehouden _ => werkgeverGehouden

/-- Art. 6:170 lid 3: zijn de werknemer en de werkgever "beiden voor de schade aansprakelijk" jegens een derde? Of de schade bij de uitvoering van de overeenkomst ontstond, vraagt dat lid niet (lezing 7). -/
@[artikel "6:170" 3]
def Werknemersschade.beidenAansprakelijk (s : Werknemersschade) : Bool := s.lijder == .derde true true

/-- Art. 7:661 lid 1: wat de werknemer de werkgever moet vergoeden. De maatstaf is die van art. 6:170 lid 3: niets, tenzij de schade het gevolg is van opzet of bewuste roekeloosheid, of uit de omstandigheden iets anders volgt. Art. 7:658 lid 2 noemt dezelfde twee fouten (`Werknemersfout.bevrijdt`). Valt de schade buiten lid 1, dan kan art. 6:170 lid 3 zelf nog gelden, en anders gelden de gewone regels. -/
@[artikel "7:661" 1, artikel "6:170" 3, artikel "7:658" 2]
def Werknemersschade.teVergoeden (s : Werknemersschade) : Nat :=
  if s.onderLid1 || s.beidenAansprakelijk then art6_170_lid3_deelOndergeschikte s.volgensGewoneRegels s.fout.bevrijdt s.volgensGewoneRegels s.andersUitOmstandigheden else s.volgensGewoneRegels

/-- **Een werknemer die een fout maakt, betaalt de schade van zijn baas niet**, ook geen deel, behalve bij opzet of bewuste roekeloosheid. De omstandigheden kunnen beide kanten op tot iets anders leiden. Schade die hij zijn werkgever buiten het werk toebrengt, betaalt hij gewoon. -/
theorem art7_661_lid1_fout (n a : Nat) (h : a ≤ n) : let s : Werknemersschade := { volgensGewoneRegels := n }
    s.teVergoeden = 0 ∧ { s with fout := .geen }.teVergoeden = 0 ∧ { s with fout := .opzet }.teVergoeden = n ∧ { s with fout := .bewustRoekeloos }.teVergoeden = n ∧ { s with andersUitOmstandigheden := some a }.teVergoeden = a ∧
    { s with fout := .opzet, andersUitOmstandigheden := some a }.teVergoeden = a ∧ { s with bijUitvoering := false }.teVergoeden = n ∧ (∀ w, { s with lijder := .derde true w }.teVergoeden = 0 ∧ { s with lijder := .derde false w }.teVergoeden = n) := by
  simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werknemersschade.beidenAansprakelijk, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte, Nat.min_eq_right h]

/-- **Rijdt een koerier een klant aan, dan kan zijn werkgever die schade niet op hem verhalen.** De werkgever is volgens art. 6:170 aansprakelijk, dus valt de schade onder art. 7:661. Wat hij dan van de koerier terugkrijgt, is precies het deel van art. 6:170 lid 3. -/
theorem art7_661_en_6_170 (n : Nat) (fout : Werknemersfout) (anders : Option Nat) : let s : Werknemersschade := { volgensGewoneRegels := n, lijder := .derde ((Werkverband.zakelijk true true).aansprakelijk true) true, fout := fout, andersUitOmstandigheden := anders }
    s.teVergoeden = art6_170_lid3_deelOndergeschikte n fout.bevrijdt n anders ∧ { s with fout := .onvoorzichtig, andersUitOmstandigheden := none }.teVergoeden = 0 := by
  simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werkverband.aansprakelijk, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte]

/-- **Ook voor schade buiten de uitvoering van het werk kan de werkgever niet altijd bij de werknemer terecht.** Zijn beiden jegens de derde aansprakelijk, dan beschermt art. 6:170 lid 3 de werknemer net zo. Is een van beiden dat niet, of lijdt de werkgever zelf de schade, dan gelden de gewone regels. -/
theorem art7_661_buitenUitvoering (n : Nat) (fout : Werknemersfout) (anders : Option Nat) : let s (lijder : Schadelijder) : Werknemersschade := { volgensGewoneRegels := n, bijUitvoering := false, lijder := lijder, fout := fout, andersUitOmstandigheden := anders }
    (s (.derde true true)).teVergoeden = art6_170_lid3_deelOndergeschikte n fout.bevrijdt n anders ∧ (s (.derde true false)).teVergoeden = n ∧ (s (.derde false true)).teVergoeden = n ∧ (s .werkgever).teVergoeden = n ∧
    ({ volgensGewoneRegels := n, bijUitvoering := false, lijder := .derde true true } : Werknemersschade).teVergoeden = 0 := by
  simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werknemersschade.beidenAansprakelijk, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte]

/-- **Verwondt een werknemer een collega, dan haalt de werkgever het doorbetaalde loon niet bij hem terug** (art. 6:107a lid 4), en ook andere schade niet (art. 7:661). Bij opzet en bij bewuste roekeloosheid kan het allebei wel. Volgt uit de omstandigheden iets anders, dan bepaalt dat bij art. 7:661 wat hij betaalt. Art. 6:107a lid 4 noemt de omstandigheden niet; `Loonschade.verhaal` heeft ze daarom niet als invoer. -/
theorem art7_661_en_6_107a (l : Loonschade) (z : Ziektegeval) (k v n a : Nat) (fout : Werknemersfout) :
    let s (anders : Option Nat) : Werknemersschade := { volgensGewoneRegels := n, fout := fout, andersUitOmstandigheden := anders }
    l.verhaal (.werknemer (s none).fout.bevrijdt) z k v = (if fout = .opzet ∨ fout = .bewustRoekeloos then l.verhaal .buitenstaander z k v else 0) ∧ (s none).teVergoeden = (if fout = .opzet ∨ fout = .bewustRoekeloos then n else 0) ∧
    (s (some a)).teVergoeden = min n a := by
  cases fout <;> simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte, Loonschade.verhaal]

/-- **Dezelfde fout legt de schade bij de werknemer, of hij nu zichzelf verwondt of de spullen van zijn werkgever beschadigt.** Wie onvoorzichtig is, krijgt zijn eigen schade vergoed (art. 7:658 lid 2) en betaalt die van de werkgever niet (art. 7:661 lid 1). Bij opzet of bewuste roekeloosheid is het allebei andersom, als de werkgever die bij
art. 7:658 ook bewijst en de schade er in belangrijke mate door komt. -/
theorem art7_661_en_7_658 (n : Nat) (h : 0 < n) (fout : Werknemersfout) : let zelf := { voorbeeldval with verwijt := (fout, bewezenStelling), inBelangrijkeMate := bewezenStelling }
    (Werkgeversgrond.werkschade zelf).aansprakelijk (some voorbeelddienstverband) false = !decide (0 < ({ volgensGewoneRegels := n, fout := fout } : Werknemersschade).teVergoeden) := by
  have g : (Werkgeversgrond.werkschade { voorbeeldval with verwijt := (fout, bewezenStelling), inBelangrijkeMate := bewezenStelling }).aansprakelijk (some voorbeelddienstverband) false = !fout.bevrijdt := by cases fout <;> decide
  simp only [g]
  cases fout <;> simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte, h]

/-- **Verwondt een werknemer een collega en moet de werkgever die collega betalen, dan krijgt hij dat alleen terug bij opzet of bewuste roekeloosheid, tenzij uit de omstandigheden iets anders volgt** (art. 7:661 lid 1, tweede zin); dan geldt wat daaruit volgt, tot hoogstens de hele schade. Het maakt niet uit of de werkgever betaalt omdat hij te weinig
zorg nam (art. 7:658 lid 2), voor de fout van de werknemer (art. 6:170) of op een andere grond. -/
theorem art7_661_collega (g : Werkgeversgrond) (c : Option Contract) (bedrijf : Bool) (n a : Nat) (fout : Werknemersfout) (h : g.aansprakelijk c bedrijf = true) :
    let s (anders : Option Nat) : Werknemersschade := { volgensGewoneRegels := n, lijder := .derde (g.aansprakelijk c bedrijf) true, fout := fout, andersUitOmstandigheden := anders }
    (s none).teVergoeden = (if fout.bevrijdt then n else 0) ∧ (s (some a)).teVergoeden = min n a ∧
    (Werkgeversgrond.werkschade voorbeeldval).aansprakelijk (some voorbeelddienstverband) false = true ∧ (Werkgeversgrond.foutVanCollega (.zakelijk true true) true).aansprakelijk (some voorbeelddienstverband) false = true := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> cases hf : fout.bevrijdt <;> simp [Werknemersschade.teVergoeden, Werknemersschade.onderLid1, art6_170_lid3_deelOndergeschikte, h, hf]

/-- **Een bewaker in loondienst betaalt niet voor een moment van onoplettendheid, ook al zegt titel 9 dat een bewaarnemer dat moet.** De twee antwoorden botsen en titel 10 gaat voor (art. 7:610 lid 2). Bij opzet zeggen beide titels hetzelfde. -/
theorem art7_661_bovenBewaarneming (n : Nat) (h : 0 < n) : let inDienst : Contract := ⟨.werk .bewaren true .onbepaald, .geld⟩
    let betaalt (fout : Werknemersfout) : Bool := decide (0 < ({ volgensGewoneRegels := n, fout := fout } : Werknemersschade).teVergoeden)
    let titel9 := (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)).schadeplichtig 5
    art7_610_lid2_bepalingen inDienst (art7_600_bewaarneming inDienst {}) (· != ·) (some (betaalt .onvoorzichtig)) (some titel9) = [false] ∧
    art7_610_lid2_bepalingen inDienst (art7_600_bewaarneming inDienst {}) (· != ·) (some (betaalt .opzet)) (some titel9) = [true, true] := by
  have h0 : decide (0 < ({ volgensGewoneRegels := n, fout := .onvoorzichtig } : Werknemersschade).teVergoeden) = false := by
    simp [Werknemersfout.bevrijdt, Werknemersschade.teVergoeden, Werknemersschade.onderLid1, art6_170_lid3_deelOndergeschikte]
  have h1 : decide (0 < ({ volgensGewoneRegels := n, fout := .opzet } : Werknemersschade).teVergoeden) = true := by
    simp [Werknemersfout.bevrijdt, Werknemersschade.teVergoeden, Werknemersschade.onderLid1, art6_170_lid3_deelOndergeschikte, h]
  simp only [h0, h1]
  exact art7_610_lid2_bewaarneming [] |>.imp id (·.1)

/-! ### Een ander beding (art. 7:661 lid 2) -/

/-- Art. 7:661 lid 2: hoe dwingend lid 1 en art. 6:170 lid 3 zijn. Ten nadele van de werknemer kan alleen "bij schriftelijke overeenkomst" en "slechts voor zover de werknemer te dier zake verzekerd is". -/
@[artikel "7:661" 2]
def art7_661_lid2_dwang (binnenVerzekering : Bool) : Arbeidsdwang := .tenNadeleAlleen (if binnenVerzekering then [.schriftelijk] else []) none

/-- Een beding dat de werknemer voor een schade een bedrag laat dragen (art. 7:661 lid 2). -/
@[artikel "7:661" 2]
structure Werknemersschadebeding where
  bron : Afspraakbron := .schriftelijk
  /-- Wat hij volgens het beding betaalt. -/
  bedrag : Nat
  /-- Waarvoor hij "te dier zake verzekerd is". -/
  verzekerd : Nat
  deriving DecidableEq, Repr

/-- Art. 7:661 lid 2: het beding als geheel. `zonderBeding`: wat hij volgens lid 1 of volgens art. 6:170 lid 3 draagt. Meer is ten nadele van hem. -/
@[artikel "7:661" 2]
def Werknemersschadebeding.geldigheid (b : Werknemersschadebeding) (zonderBeding : Nat) : Geldigheid :=
  (art7_661_lid2_dwang (b.bedrag ≤ b.verzekerd)).beding b.bron (zonderBeding < b.bedrag)

/-- Art. 7:661 lid 2: wat de werknemer met het beding draagt. Een vernietigbaar beding geldt tot hij het vernietigt. Daarna blijft van een schriftelijk beding over wat de verzekering dekt ("voor zover"), en van een ander beding niets. -/
@[artikel "7:661" 2]
def Werknemersschadebeding.teBetalen (b : Werknemersschadebeding) (zonderBeding : Nat) (vernietigd : Bool) : Nat :=
  if b.geldigheid zonderBeding == .geldig || !vernietigd then b.bedrag
  else if (art7_661_lid2_dwang true).beding b.bron true == .geldig then max zonderBeding b.verzekerd else zonderBeding

/-- **De werkgever kan de schade alleen op papier en alleen tot de verzekering bij de werknemer leggen.** Is hij voor € 500 verzekerd, dan mag € 500 worden afgesproken en € 500,01 niet: na vernietiging blijft € 500 over. In een cao of mondeling kan het niet. -/
theorem art7_661_lid2_verzekerd : let b (bron : Afspraakbron) (bedrag : Nat) : Werknemersschadebeding := { bron := bron, bedrag := bedrag, verzekerd := 50000 }
    (b .schriftelijk 50000).geldigheid 0 = .geldig ∧ (b .schriftelijk 50001).geldigheid 0 = .vernietigbaar ∧ (b .cao 50000).geldigheid 0 = .vernietigbaar ∧ (b .mondeling 50000).geldigheid 0 = .vernietigbaar ∧ (b .bestuursorgaan 1).geldigheid 0 = .vernietigbaar ∧
    (b .schriftelijk 50000).teBetalen 0 true = 50000 ∧ (b .schriftelijk 50001).teBetalen 0 true = 50000 ∧ (b .schriftelijk 50001).teBetalen 0 false = 50001 ∧ (b .cao 50000).teBetalen 0 true = 0 ∧
    { b .schriftelijk 50000 with verzekerd := 0 }.teBetalen 0 true = 0 ∧ (b .schriftelijk 90000).teBetalen 70000 true = 70000 := by decide

/-- **In het voordeel van de werknemer mag alles**, ook mondeling en zonder verzekering: bijvoorbeeld dat hij zelfs bij bewuste roekeloosheid niet meer dan € 100 betaalt. Een beding dat precies de wet volgt, is geen afwijking. -/
theorem art7_661_lid2_voordeel (b : Werknemersschadebeding) (n : Nat) (v : Bool) (h : b.bedrag ≤ n) : b.geldigheid n = .geldig ∧ b.teBetalen n v = b.bedrag := by
  have : b.geldigheid n = .geldig := by simp [Werknemersschadebeding.geldigheid, art7_661_lid2_dwang, Nat.not_lt.2 h, Arbeidsdwang.inVoordeel]
  exact ⟨this, by simp [Werknemersschadebeding.teBetalen, this]⟩

/-- **Lid 2 beschermt ook tegen een andere verdeling na schade van een derde** (art. 6:170 lid 3). Zonder opzet draagt de werknemer daar niets; een onverzekerd beding dat hij de helft betaalt, kan hij vernietigen, tot drie jaar nadat de werkgever er een beroep op deed (art. 7:614). -/
theorem art7_661_lid2_naSchadeDerde (beroep : Option Dag) : let wettelijk := art6_170_lid3_deelOndergeschikte 100000 false 100000; let b : Werknemersschadebeding := { bedrag := 50000, verzekerd := 0 }
    b.geldigheid wettelijk = .vernietigbaar ∧ b.teBetalen wettelijk true = 0 ∧ b.teBetalen wettelijk false = 50000 ∧
    art7_614_grond (art7_661_lid2_dwang false) b.bron true beroep = some (.andereNaBeroep beroep) ∧ art7_614_grond (art7_661_lid2_dwang true) b.bron true beroep = none := by
  refine ⟨by decide, by decide, by decide, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
