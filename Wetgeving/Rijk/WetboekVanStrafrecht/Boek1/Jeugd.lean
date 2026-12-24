import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Samenloop
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Vonnismededeling
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Leeftijdsgrens
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.JeugdTenuitvoerlegging
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Taakstraf

/-!
# Wetboek van Strafrecht, Boek 1, titel VIII A: jeugdigen en jongvolwassenen (art. 77a–77gg)

Bron: BWBR0001854, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

De verjaring voor jeugdigen (art. 77d) staat in `Boek1/Verval.lean`. Duur in dagen, tenzij anders vermeld.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 77a–77c: welk strafrecht geldt? -/

/-- Welke sancties gelden. -/
inductive Strafstelsel where
  /-- Jonger dan twaalf: het wetboek voorziet niet in een straf; vervolging sluit art. 486 Wetboek van Strafvordering uit. -/
  | geen
  | jeugd
  | volwassenen
  deriving DecidableEq, Repr

/-- De gronden waarop de rechter van het gewone stelsel kan afwijken (art. 77b lid 1 en 77c lid 1). -/
structure Afwijkingsgrond where
  ernstFeit : Bool := false
  persoonlijkheid : Bool := false
  omstandigheden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 77a–77c: het stelsel naar de leeftijd ten tijde van het feit, en of de rechter afwijkt. Zestien en zeventien: het
volwassenenrecht kan ook om de ernst van het feit. Achttien tot en met tweeëntwintig: het jeugdrecht kan alleen om de
persoonlijkheid of de omstandigheden. -/
@[artikel "77a", artikel "77b" 1, artikel "77c" 1]
def strafstelsel (leeftijd : Nat) (wijktAf : Bool := false) (g : Afwijkingsgrond := {}) : Strafstelsel :=
  if !WetboekVanStrafvordering.art486_vervolgbaar leeftijd then .geen
  else if leeftijd < 16 then .jeugd
  else if leeftijd < 18 then
    if wijktAf && (g.ernstFeit || g.persoonlijkheid || g.omstandigheden) then .volwassenen else .jeugd
  else if leeftijd < 23 && wijktAf && (g.persoonlijkheid || g.omstandigheden) then .jeugd
  else .volwassenen

/-- **De ernst van het feit werkt maar één kant op.** Zij kan een zestienjarige onder het volwassenenrecht brengen, maar een
negentienjarige niet onder het jeugdrecht. -/
theorem strafstelsel_ernst :
    strafstelsel 16 true { ernstFeit := true } = .volwassenen ∧ strafstelsel 19 true { ernstFeit := true } = .volwassenen ∧
    strafstelsel 19 true { persoonlijkheid := true } = .jeugd ∧
    strafstelsel 15 true { ernstFeit := true, persoonlijkheid := true, omstandigheden := true } = .jeugd := by decide

/-- Art. 77b lid 2: wie bij het feit nog geen achttien was, krijgt nooit levenslang, ook niet onder het volwassenenrecht.
De langste straf is dan dertig jaar. -/
@[artikel "77b" 2]
def art77b_lid2_straf (s : Strafbedreiging) (leeftijd : Nat) : Strafbedreiging :=
  if leeftijd < 18 && s.levenslang then { s with gevangenisstraf := some (.tijdelijk art10_lid4_maximum) } else s

theorem art77b_geenLevenslang (s : Strafbedreiging) (l : Nat) (h : l < 18) :
    (art77b_lid2_straf s l).levenslang = false := by
  unfold art77b_lid2_straf
  by_cases hs : s.levenslang = true
  · have hg : s.gevangenisstraf = some .levenslang := by simpa [Strafbedreiging.levenslang] using hs
    simp [h, hg, Strafbedreiging.levenslang]
  · simp [hs]

/-- De artikelen van Boek 1 die voor twaalf- tot achttienjarigen niet gelden (art. 77a). Van art. 9 blijft alleen lid 5
gelden. -/
@[artikel "77a"]
def art77a_uitgesloten : Opsomming :=
  srs!"9, 10, 14a t/m 22d, 24b, 24c, 27 t/m 36, 37a t/m 38p, 43a t/m 44, 57 t/m 62"

/-- **Art. 77a slaat art. 38v tot en met 38z over.** De vrijheidsbeperkende maatregel staat ook in de jeugdtitel (art. 77we
verklaart art. 38v van toepassing), maar voor het langdurige toezicht van art. 38z ontbreekt een regel. Art. 77g lid 1
laat alleen de maatregelen van de titel zelf toe; zo gelezen geldt art. 38z niet voor jeugdigen, hoewel art. 77a het niet
uitsluit. -/
theorem art77a_38zNietUitgesloten :
    art77a_uitgesloten.bevat sr!"38z" = false ∧ art77a_uitgesloten.bevat sr!"38m" = true := by decide

/-! ## Art. 77e en 77f: afdoening door politie en officier -/

/-- Een project in plaats van een proces-verbaal ("Halt", art. 77e). -/
@[artikel "77e"]
structure Haltvoorstel where
  leeftijd : Nat
  /-- Lid 1: het feit is bij algemene maatregel van bestuur aangewezen. -/
  feitAangewezen : Bool
  toestemmingOfficier : Bool
  /-- Lid 2: mondeling en schriftelijk verteld dat meedoen niet verplicht is en wat weigeren kan betekenen. -/
  voorgelicht : Bool
  /-- Lid 4. -/
  uren : Nat
  deriving DecidableEq, Repr

/-- Art. 77e lid 1–4 en 77c lid 2: is het voorstel in orde? Hoogstens twintig uren; niet voor jongvolwassenen. -/
@[artikel "77e" 1, artikel "77e" 2, artikel "77e" 3, artikel "77e" 4, artikel "77c" 2]
def Haltvoorstel.inOrde (h : Haltvoorstel) : Bool :=
  strafstelsel h.leeftijd == .jeugd && decide (h.leeftijd < 18) && h.feitAangewezen && h.toestemmingOfficier &&
    h.voorgelicht && decide (h.uren ≤ 20)

/-- Art. 77e lid 5: na behoorlijke deelneming en bericht vervalt het recht tot vervolging, tenzij het gerechtshof op beklag een bevel
geeft (art. 12i Wetboek van Strafvordering). -/
@[artikel "77e" 5]
def art77e_lid5_vervallen (behoorlijkDeelgenomen berichtGegeven : Bool) (beklag : Option WetboekVanStrafvordering.Beklag) : Bool :=
  behoorlijkDeelgenomen && berichtGegeven && !bevelTotVervolging beklag

/-- Wie een jeugdige begeleidt. -/
inductive Begeleider where
  /-- Een gecertificeerde instelling (art. 1.1 Jeugdwet). -/
  | gecertificeerdeInstelling
  /-- Een reclasseringsinstelling (art. 14c lid 6). -/
  | reclassering
  /-- Een particulier, alleen in bijzondere gevallen na overleg (art. 77aa lid 1). -/
  | particulier
  deriving DecidableEq, Repr

/-- Art. 77f lid 1: een aanwijzing in de strafbeschikking: hoogstens zes maanden. De reclassering kan vanaf zestien jaar; aan
haar aanwijzing stelt onderdeel b geen uitdrukkelijke termijn, maar "in plaats daarvan" is hier gelezen als met dezelfde
grens. -/
@[artikel "77f" 1]
def art77f_lid1_toegestaan (leeftijd : Nat) (door : Begeleider) (duur : Nat) : Bool :=
  decide (duur ≤ maand 6) && match door with
    | .gecertificeerdeInstelling => true
    | .reclassering => decide (16 ≤ leeftijd)
    | .particulier => false

/-- Art. 77f lid 2: een taakstraf bij strafbeschikking: hoogstens zestig uren. Voor volwassenen is dat 180 (art. 257a lid 2
onder a Wetboek van Strafvordering). -/
@[artikel "77f" 2]
def art77f_lid2_maximumUren : Nat := 60

/-- Art. 77f lid 2: mag deze sanctie in de strafbeschikking? Voor een taakstraf van een jeugdige geldt het lagere maximum, voor de rest art. 257a
lid 2 Wetboek van Strafvordering. -/
@[artikel "77f" 2]
def art77f_lid2_toegestaan (s : WetboekVanStrafvordering.Art257a_Sanctie) : Bool :=
  s.toegestaan && match s with | .taakstraf u => decide (u ≤ art77f_lid2_maximumUren) | _ => true

/-- Honderd uur mag bij een volwassene, niet bij een jeugdige. Een rijontzegging van zes maanden kan bij allebei. -/
example : (WetboekVanStrafvordering.Art257a_Sanctie.taakstraf 100).toegestaan = true ∧ art77f_lid2_toegestaan (.taakstraf 100) = false ∧
    art77f_lid2_toegestaan (.rijontzegging 6) = true := by decide

/-! ## Art. 77g–77n en 77r: de straffen -/

/-- Art. 77h lid 1 en 2: de hoofdstraffen. -/
@[artikel "77h" 1, artikel "77h" 2]
inductive Jeugdhoofdstraf where
  | jeugddetentie (dagen : Nat)
  /-- Uren werkstraf en uren leerstraf. -/
  | taakstraf (werk leer : Nat)
  | geldboete (euro : Nat)
  deriving DecidableEq, Repr

/-- Art. 77h lid 3: de bijkomende straffen. -/
@[artikel "77h" 3]
inductive Jeugdbijkomend where
  | verbeurdverklaring
  /-- Ontzegging van de bevoegdheid motorrijtuigen te besturen. -/
  | ontzeggingRijden
  deriving DecidableEq, Repr

/-- Art. 77h lid 4: de maatregelen. -/
@[artikel "77h" 4]
inductive Jeugdmaatregel where
  /-- a -/ | plaatsingInrichting
  /-- b -/ | gedragsmaatregel
  /-- c -/ | onttrekking
  /-- d -/ | ontneming
  /-- e -/ | schadevergoeding
  /-- f -/ | vrijheidsbeperking
  deriving DecidableEq, Repr

/-- Art. 77i lid 1: de langste jeugddetentie: twaalf maanden onder de zestien, anders vierentwintig. -/
@[artikel "77i" 1]
def art77i_maximum (leeftijd : Nat) : Nat := if leeftijd < 16 then maand 12 else maand 24

/-- Art. 77h, 77i, 77l en 77m: blijft de hoofdstraf binnen de grenzen? Jeugddetentie alleen bij een misdrijf en minstens een
dag; elk deel van een taakstraf hoogstens 200 uren; een geldboete van € 3 tot de tweede categorie. -/
@[artikel "77h" 1, artikel "77i" 1, artikel "77i" 2, artikel "77l" 1, artikel "77m" 1, artikel "77m" 2, artikel "77m" 3]
def Jeugdhoofdstraf.toegestaan (soort : Feitsoort) (leeftijd : Nat) : Jeugdhoofdstraf → Bool
  | .jeugddetentie d => soort == .misdrijf && decide (1 ≤ d) && decide (d ≤ art77i_maximum leeftijd)
  | .taakstraf w l => decide (w ≤ 200) && decide (l ≤ 200)
  | .geldboete e => decide (art23_lid2_minimum ≤ e) && decide (e ≤ art23_lid4_bedrag .tweede)

/-- Art. 77m lid 4: meer taakstraffen samen: hoogstens 240 uren. -/
@[artikel "77m" 4]
def art77m_lid4_totaal (taakstraffen : List (Nat × Nat)) : Bool :=
  decide ((taakstraffen.map fun (w, l) => w + l).sum ≤ 240)

/-- **Eén gecombineerde taakstraf kan langer zijn dan twee losse.** Lid 4 geldt "indien meer dan één taakstraf wordt
opgelegd". Een combinatie van 200 uren werk en 200 uren leren is volgens art. 77h lid 2 onder c één taakstraf; letterlijk
gelezen kan die 400 uren duren. -/
theorem art77m_combinatie :
    (Jeugdhoofdstraf.taakstraf 200 200).toegestaan .misdrijf 15 = true ∧
    art77m_lid4_totaal [(200, 0), (0, 200)] = false := by decide

/-- **De straf bij het wetboekartikel doet er voor een jeugdige niet toe.** Art. 77g lid 1: in plaats van de gestelde straf
komt die van deze titel. Voor moord en voor diefstal is het maximum gelijk. -/
@[artikel "77g" 1]
def jeugdmaximum (_ : Strafbedreiging) (soort : Feitsoort) (leeftijd : Nat) : Option Nat :=
  if soort == .misdrijf then some (art77i_maximum leeftijd) else none

/-- Wat een zestienjarige riskeert bij een misdrijf met levenslang: twee jaar volgens het jeugdrecht, dertig jaar als de
rechter het volwassenenrecht toepast. -/
theorem zestienjarige_verschil :
    jeugdmaximum levenslangOfBoete .misdrijf 16 = some (jaar 2) ∧
    (art77b_lid2_straf levenslangOfBoete 16).gevangenisstraf = some (.tijdelijk (jaar 30)) := by decide

/-- Art. 77g lid 2 en 3: straffen en maatregelen kunnen los en samen worden opgelegd; art. 9 lid 3 en 4 gelden hier niet. -/
@[artikel "77g" 2, artikel "77g" 3]
def art77g_combinatieMogelijk (_ : List Jeugdhoofdstraf) (_ : List Jeugdbijkomend) (_ : List Jeugdmaatregel) : Bool := true

/-- Art. 77i lid 3 en 77m lid 5: voorarrest gaat van jeugddetentie en taakstraf af zoals in art. 27. -/
@[artikel "77i" 3, artikel "77m" 5]
def Jeugdhoofdstraf.aftrek (v : Voorarrest) : Jeugdhoofdstraf → Aftrek
  | .jeugddetentie d => art27_aftrek v (.hechtenis d)
  | .taakstraf w l => art27_aftrek v (.taakstraf (w + l))
  | .geldboete _ => .geen

/-- Art. 77l lid 1: betaling in gedeelten mag bij een jeugdige bij elke boete. Alleen de termijnen van art. 24a lid 3 blijven
gelden, niet de grenzen van € 225 en € 45. -/
@[artikel "77l" 1]
def Termijnbetaling.toegestaanJeugd (t : Termijnbetaling) : Bool :=
  t.termijnen.length + 1 == t.gedeelten.length &&
    t.termijnen.all (fun d => decide (maand 1 ≤ d) && decide (d ≤ maand 3)) &&
    decide (t.termijnen.sum ≤ if t.strafbeschikking then jaar 1 else jaar 2)

example : ({ gedeelten := [20, 20], termijnen := [30] } : Termijnbetaling).toegestaan = false ∧
    ({ gedeelten := [20, 20], termijnen := [30] } : Termijnbetaling).toegestaanJeugd = true := by decide

/-- Art. 77l lid 2 en 77n: vervangende jeugddetentie in dagen. Bij een taakstraf is zij verplicht en gelden de grenzen van
art. 22d. Bij een geldboete kan de rechter haar bevelen; een maximum noemt art. 77l niet. -/
@[artikel "77l" 2, artikel "77n" 1, artikel "77n" 2, artikel "77n" 3]
def Jeugdhoofdstraf.vervangend (rechterBeveelt : Bool) : Jeugdhoofdstraf → Option (Option Nat)
  | .taakstraf w l => some (some (max 1 (min ((w + l) / 2) (maand 4))))
  | .geldboete _ => if rechterBeveelt then some none else none
  | .jeugddetentie _ => none

/-- **Voor de vervangende jeugddetentie bij een geldboete ontbreekt een maximum.** De uitkomst `some none` betekent: wel
detentie, geen grens. Art. 24c, met een dag per € 25 en een jaar, is voor jeugdigen uitgesloten (art. 77a). -/
theorem art77l_zonderMaximum (e : Nat) : (Jeugdhoofdstraf.geldboete e).vervangend true = some none ∧
    art77a_uitgesloten.bevat sr!"24c" = true := ⟨rfl, by decide⟩

/-- Art. 77ma lid 1 onder b: zonder art. 181, dat art. 22b wel noemt. -/
@[artikel "77ma" 1]
def art77ma_lid1_b : Opsomming := srs!"240b, 248a, 248b, 248c, 250"

/-- Art. 77ma: mag een jeugdige alleen een taakstraf krijgen? Er is geen regel bij herhaling zoals in art. 22b lid 2, en ook
naast een gedragsmaatregel of plaatsing in een inrichting mag het. -/
@[artikel "77ma" 1, artikel "77ma" 2]
def art77ma_taakstrafToegestaan (f : TaakstrafFeiten) (naastJeugddetentieOfMaatregel : Bool) : Bool :=
  naastJeugddetentieOfMaatregel ||
    !((f.straf.jarenOfMeer 6 && f.ernstigeInbreukLichaam) || art77ma_lid1_b.bevat f.artikel)

/-- Voor een jeugdige gelden minder beperkingen aan de taakstraf dan voor een volwassene. -/
theorem art77ma_soepeler (f : TaakstrafFeiten) (h : art22b_taakstrafToegestaan f = true) :
    art77ma_taakstrafToegestaan f f.naastVrijheidsbeneming = true := by
  have hb : ∀ a, art77ma_lid1_b.bevat a = true → art22b_lid1_b.bevat a = true := by
    intro a ha
    simp only [art77ma_lid1_b, art22b_lid1_b, Opsomming.bevat, List.any_cons, List.any_nil, Bool.or_eq_true] at ha ⊢
    exact Or.inr ha
  simp only [art22b_taakstrafToegestaan, art77ma_taakstrafToegestaan, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h ⊢
  rcases h with h | ⟨⟨h1, h2⟩, -⟩
  · exact .inl h
  · refine .inr ⟨h1, ?_⟩
    cases hc : art77ma_lid1_b.bevat f.artikel with
    | false => rfl
    | true => rw [hb _ hc] at h2; exact absurd h2 (by decide)

/-- Art. 77r: de rij-ontzegging kan alleen in de gevallen van art. 179, 179a en 180 Wegenverkeerswet 1994 en art. 30 lid 6
van de Wet aansprakelijkheidsverzekering motorrijtuigen. -/
@[artikel "77r"]
def art77r_mogelijk (gevalWegenverkeerswet gevalWam : Bool) : Bool := gevalWegenverkeerswet || gevalWam

vereist Wegenverkeerswet1994 art "179" voor art77r_mogelijk omdat "wanneer ontzegging mogelijk is"

/-! ## Art. 77s–77we: de maatregelen -/

/-- Art. 77s lid 1–5: kan de rechter plaatsing in een inrichting opleggen? De eisen van tbs (art. 37a), plus het belang van
de ontwikkeling van de jeugdige. `z.stoornisTijdensFeit` en `z.veiligheidEist` hebben dezelfde betekenis. -/
@[artikel "77s" 1, artikel "77s" 2, artikel "77s" 4, artikel "77s" 5]
def art77s_mogelijk (z : TbsZaak) (belangOntwikkeling : Bool) (advies : Option Gedragsadvies) (weigert : Bool) : Bool :=
  z.mogelijk && belangOntwikkeling && art37a_adviesVoldoende advies weigert

/-- Art. 77s lid 3: naast de maatregel kan de rechter van straf afzien, zoals bij tbs. -/
@[artikel "77s" 3]
def art77s_lid3_strafErnaast (toerekenbaar rechterZietAf : Bool) : Bool := art37a_lid2_strafErnaast toerekenbaar rechterZietAf

/-- Art. 77s lid 6: wie de maatregel uitvoert: een justitiële jeugdinrichting, of een andere plaats. -/
@[artikel "77s" 6]
inductive Plaatsing where
  | justitieleJeugdinrichting
  | elders
  deriving DecidableEq, Repr

/-- Art. 77s lid 7: de maatregel geldt drie jaar. -/
@[artikel "77s" 7]
def art77s_lid7_duur : Nat := jaar 3

/-- Art. 77t lid 1: de voorwaarden tijdens de voorwaardelijke beëindiging. -/
@[artikel "77t" 1]
def art77t_lid1_voldoet (nieuwStrafbaarFeit werktMeeIdentificatie werktMeeToezicht : Bool) : Bool :=
  !nieuwStrafbaarFeit && werktMeeIdentificatie && werktMeeToezicht

/-- Art. 77t lid 2: wanneer de maatregel onvoorwaardelijk eindigt: een jaar na de voorwaardelijke beëindiging, of aan het
eind van de langste verlenging. De verlenging "als bedoeld in artikel 77tb" is met dat artikel vervallen; zij staat nu in
het Wetboek van Strafvordering. Wanneer de voorwaardelijke beëindiging begint, volgt uit art. 6:2:22 en 6:6:31 van dat wetboek. In dagen na
het onherroepelijk worden. -/
@[artikel "77t" 2]
def art77t_lid2_eind (p : WetboekVanStrafvordering.PijMaatregel) (eindVerlenging : Option Nat) : Nat :=
  eindVerlenging.getD (p.voorwaardelijkEinde + jaar 1)

/-- **Zonder verlenging duurt de maatregel precies de drie jaar van art. 77s lid 7**: twee jaar vast en een jaar voorwaardelijk. -/
theorem art77t_drieJaar : art77t_lid2_eind {} none = art77s_lid7_duur := by decide

/-- Een verdachte voor wie de gedragsmaatregel wordt overwogen (art. 77w). -/
@[artikel "77w"]
structure Gedragsmaatregel where
  /-- Leeftijd bij het feit. -/
  leeftijd : Nat
  /-- Lid 1 onder a: de ernst, of veelvuldige misdrijven of veroordelingen. -/
  ernstOfVeelvuldig : Bool
  /-- Lid 1 onder b. -/
  belangOntwikkeling : Bool
  /-- Lid 2: advies van de raad voor de kinderbescherming. -/
  adviesRaad : Bool
  /-- Lid 2: gesteund of uitgebracht door een gedragsdeskundige. -/
  gedragsdeskundige : Bool
  /-- Lid 2: niet ouder dan een jaar, of ouder met instemming van het openbaar ministerie en de verdachte. -/
  adviesBruikbaar : Bool
  /-- Lid 8, in dagen. -/
  duur : Nat
  deriving DecidableEq, Repr

/-- Art. 77w lid 1, 2 en 8: kan de maatregel worden opgelegd? Voor een jongvolwassene is het advies van de raad niet nodig.
Duur zes maanden tot een jaar. -/
@[artikel "77w" 1, artikel "77w" 2, artikel "77w" 8]
def Gedragsmaatregel.mogelijk (g : Gedragsmaatregel) : Bool :=
  g.ernstOfVeelvuldig && g.belangOntwikkeling && g.gedragsdeskundige && g.adviesBruikbaar &&
    (g.adviesRaad || (decide (18 ≤ g.leeftijd) && decide (g.leeftijd < 23))) &&
    decide (maand 6 ≤ g.duur) && decide (g.duur ≤ jaar 1)

/-- Art. 77w lid 3–5 en 77wa: waaruit het programma bestaat. -/
@[artikel "77w" 3, artikel "77w" 4, artikel "77w" 5, artikel "77wa" 1]
inductive Programmaonderdeel where
  | instelling
  | ambulant
  | nachtverblijfInrichting
  | elektronischToezicht
  /-- Art. 77wa: jeugdhulp in de zin van de Jeugdwet. De raad meldt dat meteen aan de gecertificeerde instelling (lid 2). -/
  | jeugdhulp
  deriving DecidableEq, Repr

/-- Art. 77wa lid 2: moet de raad de gecertificeerde instelling inlichten? -/
@[artikel "77wa" 2]
def art77wa_lid2_mededeling (programma : List Programmaonderdeel) : Bool := programma.contains .jeugdhulp

/-- Art. 77w lid 6 en 7: dadelijk uitvoerbaar bij ernstig gevaar voor herhaling of belastend gedrag, als dat in het belang van
de jeugdige is, zolang de rechter in hoger beroep het bevel niet opheft. -/
@[artikel "77w" 6, artikel "77w" 7]
def art77w_lid6_dadelijkUitvoerbaar (gevaarHerhalingOfBelastend belangJeugdige opgeheven : Bool) : Bool :=
  gevaarHerhalingOfBelastend && belangJeugdige && !opgeheven

/-- Art. 77w lid 9: een nieuwe gedragsmaatregel of plaatsing in een inrichting beëindigt de oude. -/
@[artikel "77w" 9]
def art77w_lid9_eindigt (nieuw : Option Jeugdmaatregel) (onherroepelijk : Bool) : Bool :=
  onherroepelijk && (nieuw == some .gedragsmaatregel || nieuw == some .plaatsingInrichting)

/-- Art. 77wb: de vervangende jeugddetentie bij de gedragsmaatregel: hoogstens een maand per maand maatregel. -/
@[artikel "77wb" 1, artikel "77wb" 2]
def art77wb_vervangendMaximum (maandenMaatregel : Nat) : Nat := maand maandenMaatregel

/-- **Wie zijn gedragsmaatregel niet uitvoert, kan even lang vastzitten als het maximum van de jeugddetentie zelf.** Voor
een jeugdige onder de zestien is dat twaalf maanden, naast een eventuele jeugddetentie voor het feit. -/
theorem art77wb_gelijkAanMaximum : art77wb_vervangendMaximum 12 = art77i_maximum 15 := by decide

/-- Art. 77we: de vrijheidsbeperkende maatregel voor jeugdigen volgt art. 38v en 38w lid 2–4, met jeugddetentie in plaats van
hechtenis. -/
@[artikel "77we" 1, artikel "77we" 2]
def art77we_vervangendTotaal (perKeer overtredingen : Nat) : Option Nat := art38w_totaal perKeer overtredingen

/-- Art. 77we lid 2: jeugddetentie wordt hechtenis als hij bij de aanvang achttien is en het vonnis dat bepaalt (art. 6:3:10 lid 3 Wetboek van
Strafvordering). -/
@[artikel "77we" 2]
def art77we_vorm (leeftijdBijAanvang : Nat) (vonnisBepaalt : Bool) : WetboekVanStrafvordering.VervangendVoorJeugd :=
  WetboekVanStrafvordering.art6_3_10_vorm leeftijdBijAanvang vonnisBepaalt

/-! ## Art. 77x–77bb: voorwaardelijke straffen -/

/-- Art. 77x: hoeveel voorwaardelijk kan. Anders dan bij volwassenen geldt geen grens naar de lengte. Plaatsing in een
inrichting kan alleen helemaal voorwaardelijk. Verbeurdverklaring en andere maatregelen noemt het artikel niet. -/
@[artikel "77x" 1, artikel "77x" 2]
def Jeugdbijkomend.voorwaardelijk : Jeugdbijkomend → VoorwaardelijkDeel
  | .ontzeggingRijden => .geheel
  | .verbeurdverklaring => .nietMogelijk

@[artikel "77x" 1, inherit_doc Jeugdbijkomend.voorwaardelijk]
def Jeugdhoofdstraf.voorwaardelijk (_ : Jeugdhoofdstraf) : VoorwaardelijkDeel := .geheel

@[artikel "77x" 2, inherit_doc Jeugdbijkomend.voorwaardelijk]
def Jeugdmaatregel.voorwaardelijk : Jeugdmaatregel → VoorwaardelijkDeel
  | .plaatsingInrichting => .geheel
  | _ => .nietMogelijk

/-- Art. 77y lid 1: de proeftijd is hoogstens twee jaar. Voor volwassenen is dat drie, soms tien jaar (art. 14b). -/
@[artikel "77y" 1]
def art77y_proeftijdMaximum : Nat := jaar 2

/-- Art. 77y lid 2: wat de proeftijd laat ingaan. -/
@[artikel "77y" 2]
inductive Proeftijdstart where
  /-- a: een kennisgeving is uitgereikt of toegezonden; veertien dagen na de einduitspraak. -/
  | kennisgeving (uitspraak : Dag)
  /-- b: de kennisgeving moet worden betekend; veertien dagen na de betekening. -/
  | betekening (betekend : Dag)
  /-- c: de voorwaarden zijn dadelijk uitvoerbaar (art. 77za). -/
  | dadelijkUitvoerbaar (uitspraak : Dag)
  deriving DecidableEq, Repr

/-- Art. 77y lid 2: de ingangsdag: de vijftiende dag erna, of meteen. Is op tijd een rechtsmiddel ingesteld, dan gaat de
proeftijd in geval a en b nog niet in. -/
@[artikel "77y" 2]
def Proeftijdstart.ingang (rechtsmiddel : Bool) : Proeftijdstart → Option Dag
  | .kennisgeving d | .betekening d => if rechtsmiddel then none else some (d + 15)
  | .dadelijkUitvoerbaar d => some d

/-- Art. 77y lid 2 en 77bb: welke start hoort bij de mededeling van art. 366a Wetboek van Strafvordering? -/
@[artikel "77y" 2]
def proeftijdstart (m : WetboekVanStrafvordering.Voorwaardenmededeling) (uitspraak betekening : Dag) : Proeftijdstart :=
  match m with
  | .uitgereikt | .toegezonden => .kennisgeving (m.teltVanaf uitspraak betekening)
  | .betekend => .betekening (m.teltVanaf uitspraak betekening)

/-- **Onvindbaar zijn verschuift de proeftijd.** Wie op de zitting de mededeling krijgt, begint vijftien dagen na de uitspraak; wie haar pas een
jaar later krijgt betekend, begint een jaar later. -/
theorem proeftijdstart_verschil (u : Nat) :
    (proeftijdstart .uitgereikt u (u + 365)).ingang false = some (u + 15) ∧
    (proeftijdstart .betekend u (u + 365)).ingang false = some (u + 380) := by
  constructor <;> rfl

/-- Art. 77z lid 2: de bijzondere voorwaarden: die van art. 14c en onderwijs. -/
@[artikel "77z" 2]
inductive Jeugdvoorwaarde where
  /-- 1°–13° en 15°: dezelfde als art. 14c lid 2. -/
  | algemeen (v : BijzondereVoorwaarde)
  /-- 14°: onderwijs volgen, in dagen; hoogstens zo lang als de proeftijd. -/
  | onderwijs (duur : Nat)
  deriving DecidableEq, Repr

/-- Art. 77z lid 2: is de voorwaarde toegestaan? Anders dan art. 14c lid 5 verwijst art. 77z niet naar het minimum van
art. 23; de grenzen onder 3° en 4° staan in de tekst zelf. -/
@[artikel "77z" 2]
def Jeugdvoorwaarde.toegestaan (proeftijd maximumBoete opgelegdeBoete : Nat) : Jeugdvoorwaarde → Bool
  | .algemeen (.waarborgsom e) => decide (e ≤ maximumBoete - opgelegdeBoete)
  | .algemeen (.stortingFonds e) => decide (e ≤ maximumBoete)
  | .algemeen _ => true
  | .onderwijs d => decide (d ≤ proeftijd)

/-- Art. 77z lid 1, 3 en 4: voldoet de jeugdige aan de voorwaarden? Dezelfde regel als art. 14c lid 1 en 3. -/
@[artikel "77z" 1, artikel "77z" 3, artikel "77z" 4]
def art77z_voldoet (p : Proeftijdgedrag) : Bool := p.voldoet

/-- Art. 77z lid 5: kan deze voorwaarde uit jeugdhulp bestaan? Opneming, behandeling, ander gedrag en gedragsinterventie. -/
@[artikel "77z" 5]
def Jeugdvoorwaarde.jeugdhulpMogelijk : Jeugdvoorwaarde → Bool
  | .algemeen .opnemingZorginstelling | .algemeen .behandeling | .algemeen .anderGedrag
  | .algemeen .gedragsinterventie => true
  | _ => false

/-- Art. 77za: dadelijk uitvoerbaar bij ernstig gevaar voor een misdrijf tegen het lichaam, zoals art. 14e. -/
@[artikel "77za"]
def art77za_dadelijkUitvoerbaar (ernstigGevaarGeweldsmisdrijf : Bool) : Bool := ernstigGevaarGeweldsmisdrijf

/-- Art. 77aa lid 1–4: wie toezicht houdt: de gecertificeerde instelling altijd, een particulier in bijzondere gevallen na
overleg, de reclassering vanaf zestien jaar. Lid 2: bij een ondertoezichtstelling kan de instelling ook hulp geven. -/
@[artikel "77aa" 1, artikel "77aa" 2, artikel "77aa" 3, artikel "77aa" 4]
def art77aa_toezicht (leeftijd : Nat) (bijzonderGevalNaOverleg : Bool) : Begeleider → Bool
  | .gecertificeerdeInstelling => true
  | .particulier => bijzonderGevalNaOverleg
  | .reclassering => decide (16 ≤ leeftijd)

/-- Art. 77aa lid 2: hulp en steun door de gecertificeerde instelling, als de veroordeelde naar art. 1:255 van het Burgerlijk Wetboek onder
toezicht is gesteld. `gesteld`: de feiten waarop de kinderrechter dat deed; `none`: geen ondertoezichtstelling. -/
@[artikel "77aa" 2]
def art77aa_lid2_hulpEnSteun (gesteld : Option BurgerlijkWetboek.Toezichtsfeiten) : Bool := gesteld.any (·.grond)

/-- **Ouders die de nodige zorg aanvaarden, houden ook deze opdracht tegen**: dan is er geen grond voor ondertoezichtstelling. Toezicht op de
voorwaarden door dezelfde instelling (lid 1) kan wel. -/
theorem art77aa_lid2_zorgAanvaard (bedreigd uitzicht : Bool) (l : Nat) (b : Bool) :
    art77aa_lid2_hulpEnSteun (some ⟨bedreigd, false, uitzicht⟩) = false ∧ art77aa_toezicht l b .gecertificeerdeInstelling = true := by
  cases bedreigd <;> exact ⟨rfl, rfl⟩

/-- Art. 77bb: de mededeling van een voorwaardelijke veroordeling volgt art. 366a Wetboek van Strafvordering. -/
@[artikel "77bb"]
def art77bb_mededeling (art77xToegepast : Bool) : Bool := art77xToegepast

/-! ## Art. 77gg: poging, deelneming en samenloop -/

/-- Art. 77gg lid 1: voor poging, voorbereiding, deelneming en medeplichtigheid gelden dezelfde maxima als voor het voltooide
misdrijf. -/
@[artikel "77gg" 1]
def art77gg_lid1_maximum (leeftijd : Nat) (_voltooid : Bool) : Nat := art77i_maximum leeftijd

/-- Art. 77gg lid 2: meer feiten tellen als één: het maximum stijgt niet. Art. 63 geldt wel voor straffen. -/
@[artikel "77gg" 2]
def art77gg_lid2_maximum (leeftijd _aantalFeiten : Nat) : Nat := art77i_maximum leeftijd

/-- Twee feiten van negen jaar brengen een volwassene op twaalf jaar; voor een zeventienjarige blijft het twee jaar. -/
theorem art77gg_verschil : art57_gevangenisstraf [jaar 9, jaar 9] = jaar 12 ∧ art77gg_lid2_maximum 17 2 = jaar 2 := by decide

end Wetgeving.WetboekVanStrafrecht
