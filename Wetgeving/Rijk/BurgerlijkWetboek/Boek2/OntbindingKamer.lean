import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Openbaarmaking

/-!
# Burgerlijk Wetboek Boek 2: ontbinding door de Kamer van Koophandel en zonder baten

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:19a lid 1 en 2: de grondslag voor ontbinding uit het handelsregister en
gegevens over de samenstelling en bereikbaarheid van het bestuur. De ingangsdag per
bestuurder berust op overlijden, onbereikbaarheid op beide adressen of het ontbreken
van een inschrijving in de basisregistratie personen. -/
@[artikel "2:19a" 1, artikel "2:19a" 2]
structure GrondenOntbindingKamer where
  vorm : Rechtsvorm
  ingeschreven : Bool
  geregistreerdeOnderneming : Bool
  geenIngeschrevenBestuurdersEnGeenOpgaveSinds : Option Dag := none
  bestuurders : List (Option Dag) := []
  verzuimOpenbaarmakingSinds : Option Dag := none
  aanmaningBelastingaangifteZonderGevolgSinds : Option Dag := none
  rechtspersoonOnbereikbaarZonderAdreswijziging : Bool := false

/-- Art. 2:19a lid 1 onder a: of het bestuur al minstens een jaar ontbreekt of
alle ingeschreven bestuurders gedurende die periode voldoen aan de uitsluitingsgronden. -/
@[artikel "2:19a" 1]
def GrondenOntbindingKamer.bestuursgebrek (g : GrondenOntbindingKamer) (d : Dag) : Bool :=
  let minstensEenJaar := fun begin_ => decide (Kalender.jarenLater begin_ 1 ≤ d)
  if g.bestuurders.isEmpty then g.geenIngeschrevenBestuurdersEnGeenOpgaveSinds.any minstensEenJaar
  else g.bestuurders.all (·.any minstensEenJaar)

/-- Art. 2:19a lid 1 en 2: een ingeschreven vereniging of stichting zonder
geregistreerde onderneming valt onder lid 2. Daar moeten juist het bestuursgebrek
en de onbereikbaarheid samen bestaan. In de overige genoemde gevallen volstaan
twee van de vier omstandigheden. -/
@[artikel "2:19a" 1, artikel "2:19a" 2]
def GrondenOntbindingKamer.voldaan (g : GrondenOntbindingKamer) (d : Dag) : Bool :=
  let a := g.bestuursgebrek d
  let adres := g.rechtspersoonOnbereikbaarZonderAdreswijziging
  let minstensEenJaar := fun begin_ => decide (Kalender.jarenLater begin_ 1 ≤ d)
  let b := g.verzuimOpenbaarmakingSinds.any minstensEenJaar
  let belastingen := g.aanmaningBelastingaangifteZonderGevolgSinds.any minstensEenJaar
  let zonderOnderneming := ([Rechtsvorm.vereniging, .stichting]).contains g.vorm && !g.geregistreerdeOnderneming
  art2_3_rechtspersoon g.vorm && g.ingeschreven &&
    (if zonderOnderneming then a && adres else decide (2 ≤ [a, adres, b, belastingen].count true))

vereist AlgemeneWetInzakeRijksbelastingen art "9" lid 3 voor GrondenOntbindingKamer.voldaan omdat
  "art. 2:19a lid 1 onder c: aangifte vennootschapsbelasting na aanmaning"

/-- Art. 2:19a lid 3–6: het voornemen gaat aangetekend naar rechtspersoon en
ingeschreven bestuurders en wordt in het register ingeschreven. Zijn zowel de
bestuursgrond als de adresgrond aanwezig, dan wordt het voornemen ook
gepubliceerd. Na acht weken kan de Kamer beschikken als de gronden nog bestaan.
De beschikking wordt steeds in de Staatscourant bekendgemaakt. -/
@[artikel "2:19a" 3, artikel "2:19a" 4, artikel "2:19a" 5, artikel "2:19a" 6]
def GrondenOntbindingKamer.magBeschikken (g : GrondenOntbindingKamer)
    (kennisgeving : Dag) (briefAangetekendMetGronden inRegister : Bool)
    (voornemenInStaatscourant : Option Dag) (d : Dag) : Bool :=
  let beide := g.bestuursgebrek kennisgeving && g.rechtspersoonOnbereikbaarZonderAdreswijziging
  let begin_ := if beide then voornemenInStaatscourant else some kennisgeving
  let wachten := begin_.bind fun begin_ => AlgemeneTermijnenwet.einddag begin_ (.weken 8)
  g.voldaan kennisgeving && g.voldaan d && briefAangetekendMetGronden && inRegister && wachten.any (· < d)

/-- Art. 2:19a lid 7: als er baten zijn en art. 2:23 geen vereffenaar oplevert,
vereffent de Kamer, tenzij op haar verzoek al een andere vereffenaar is aangewezen. -/
@[artikel "2:19a" 7]
def art2_19a_vereffentKamer (baten : Bool) (doorRechter volgensStatuten bestuurders : List Nat) : Bool :=
  baten && (art2_23_vereffenaars false doorRechter volgensStatuten bestuurders).isEmpty

/-- Art. 2:19a lid 8: beroep, uitspraak op beroep en vernietiging hebben
verschillende publieke kennisgevingen. Tijdelijke beëindiging na de beschikking
doet de verlengingsregel van art. 3:320 werken. -/
@[artikel "2:19a" 8]
def art2_19a_beroep (ingesteld beslist vernietigd : Bool) (tijdelijkOpgehouden : Option Dag)
    (herleefd : Option Dag) : (Bool × Bool × Bool) × Option Verlenging :=
  ((ingesteld, beslist, vernietigd), tijdelijkOpgehouden.map (fun d => art2_23c_verjaring d herleefd))

/-- Een stichting zonder geregistreerde onderneming kan bij een ontbrekend bestuur
en een ontbrekende jaarrekening niet worden ontbonden zolang zij bereikbaar blijft.
Met baten en zonder andere vereffenaar neemt de Kamer de vereffening op zich. -/
theorem art2_19a_zonderOnderneming :
    let d := Datum.nr ⟨2026, 12, 1⟩
    let g : GrondenOntbindingKamer :=
      { vorm := .stichting, ingeschreven := true, geregistreerdeOnderneming := false,
        geenIngeschrevenBestuurdersEnGeenOpgaveSinds := some (Datum.nr ⟨2025, 12, 1⟩),
        verzuimOpenbaarmakingSinds := some (Datum.nr ⟨2025, 12, 1⟩) }
    g.voldaan d = false ∧
    ({ g with rechtspersoonOnbereikbaarZonderAdreswijziging := true } : GrondenOntbindingKamer).voldaan d = true ∧
    art2_19a_vereffentKamer true [] [] [] = true ∧ art2_19a_vereffentKamer true [] [1] [] = false := by decide +kernel

/-- Art. 2:19b lid 1: stukken voor de deponering na ontbinding door besluit,
zonder baten. De jaarrekening die al gepubliceerd moest zijn omvat waar vereist
ook de accountantsverklaring. -/
@[artikel "2:19b" 1]
inductive StukNaOntbinding where
  | balansEnStaatBatenLasten
  | balansEnStaatVorigBoekjaar
  | redenenGeenBaten
  | tegeldemakingEnVerdeling
  | redenenOnbetaaldeSchuldeisers
  | oudeJaarrekening (boekjaar : Nat)
  | oudeAccountantsverklaring (boekjaar : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:19b lid 1 onder c: voeg een oudere jaarrekening toe wanneer de grens
van art. 2:394 lid 3 verstreken is en openbaarmaking nog uitstaat. De toets voor de
accountantsverklaring gebruikt de controleplicht uit art. 2:393. -/
@[artikel "2:19b" 1]
def art2_19b_oudBoekjaar (boekjaar eindeBoekjaar ontbonden : Nat) (openbaar : Bool)
    (feiten : Ondernemingsfeiten) (vorm : Rechtsvorm) (grootte : Grootte) : List StukNaOntbinding :=
  if !openbaar && art2_394_uiterlijk eindeBoekjaar none < ontbonden then
    .oudeJaarrekening boekjaar ::
      (if art2_393_controleplicht feiten vorm grootte then [.oudeAccountantsverklaring boekjaar] else [])
  else []

/-- Art. 2:19b lid 1 en 2: bij beëindiging zonder baten direct na ontbinding door
besluit geldt de deponering binnen veertien dagen en daarna onverwijlde
schriftelijke mededeling aan de schuldeisers. -/
@[artikel "2:19b" 1, artikel "2:19b" 2]
def art2_19b_nageleefd (vorm : Rechtsvorm) (grond : OntbindingsgrondRechtspersoon)
    (ontbonden : Dag) (hadBaten vorigJaarGepubliceerd verkochtEnVerdeeld onbetaald : Bool)
    (oudeStukken gedeponeerdeStukken : List StukNaOntbinding)
    (gedeponeerd : Option Dag) (schriftelijkOnverwijldGemeld : Bool) : Bool × Bool :=
  let geldt := match grond with
    | .besluit .. => grond.geldt vorm && !hadBaten
    | _ => false
  let nodig := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten] ++
    (if vorigJaarGepubliceerd then [] else [.balansEnStaatVorigBoekjaar]) ++
    (if verkochtEnVerdeeld then [.tegeldemakingEnVerdeling] else []) ++
    (if onbetaald then [.redenenOnbetaaldeSchuldeisers] else []) ++ oudeStukken
  let tijdig := gedeponeerd.any (fun d => decide (ontbonden ≤ d) &&
    (AlgemeneTermijnenwet.einddag ontbonden (.dagen 14)).all (d ≤ ·))
  (!geldt || (tijdig && nodig.all gedeponeerdeStukken.contains), !geldt || schriftelijkOnverwijldGemeld)

/-- Bij beëindiging zonder baten moet het bestuur de redenen voor onbetaalde
schuldeisers deponeren en de schuldeisers schriftelijk berichten. Bij vereffening
met baten geldt die bijzondere plicht niet. -/
theorem art2_19b_onbetaald :
    let basis := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let d := Datum.nr ⟨2026, 12, 16⟩
    let grond := OntbindingsgrondRechtspersoon.besluit true {}
    art2_19b_nageleefd .beslotenVennootschap grond d false true false true [] basis (some d) false = (false, false) ∧
    art2_19b_nageleefd .beslotenVennootschap grond d false true false true []
      (basis ++ [.redenenOnbetaaldeSchuldeisers]) (some d) true = (true, true) ∧
    art2_19b_nageleefd .beslotenVennootschap grond d true true false true [] [] none false = (true, true) := by decide +kernel

/-- Art. 2:19c lid 1 en 3: de rechtbank kan op verzoek van het OM een
bestuursverbod opleggen bij onmiddellijke beëindiging met onbetaalde schuldeisers.
Ontbinding wegens overlijden van de bestuurder is uitgezonderd. -/
@[artikel "2:19c" 1, artikel "2:19c" 3]
def art2_19c_bestuursverbodMogelijk (vorm : Rechtsvorm) (grond : OntbindingsgrondRechtspersoon)
    (baten onbetaald verzoekOM overledenAlsOntbindingsgrond deponeringNageleefd
    doelbewustAanmerkelijkBenadeeld persoonlijkVerwijt : Bool) (gevallenInVoorafgaandeTweeJaar : Nat) : Bool :=
  let extraGrond := match grond with
    | .besluit .. => some (!deponeringNageleefd)
    | .beschikkingKamerVanKoophandel _ => if overledenAlsOntbindingsgrond then none else some false
    | _ => none
  grond.geldt vorm && !baten && onbetaald && verzoekOM && extraGrond.any
    (fun nietGedeponeerd => nietGedeponeerd || doelbewustAanmerkelijkBenadeeld ||
      (persoonlijkVerwijt && decide (2 ≤ gevallenInVoorafgaandeTweeJaar)))

vereist Faillissementswet art "106b" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: toepassing behalve het vijfde lid"
vereist Faillissementswet art "106c" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: overeenkomstige toepassing"
vereist Faillissementswet art "106d" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: overeenkomstige toepassing"

/-- Twee eerdere gevallen dragen het verbod alleen bij persoonlijk verwijt.
Het ontbreken van de vereiste stukken kan bij ontbinding door besluit zelfstandig
een grond zijn. Bij ontbinding mede wegens overlijden geldt de uitzondering. -/
theorem art2_19c_gronden :
    let besluit := OntbindingsgrondRechtspersoon.besluit true {}
    let kamer := OntbindingsgrondRechtspersoon.beschikkingKamerVanKoophandel true
    art2_19c_bestuursverbodMogelijk .beslotenVennootschap besluit false true true false false false false 0 = true ∧
    art2_19c_bestuursverbodMogelijk .beslotenVennootschap besluit false true true false true false false 2 = false ∧
    art2_19c_bestuursverbodMogelijk .beslotenVennootschap besluit false true true false true false true 2 = true ∧
    art2_19c_bestuursverbodMogelijk .beslotenVennootschap kamer false true true true true true true 2 = false := by decide

/-- Bij de dubbele bestuurs- en adresgrond telt de datum van publicatie.
Een eerdere brief brengt de acht weken niet eerder tot een einde. -/
theorem art2_19a_publicatietermijn :
    let k := Datum.nr ⟨2026, 9, 10⟩
    let pub := Datum.nr ⟨2026, 9, 17⟩
    let g : GrondenOntbindingKamer :=
      { vorm := .stichting, ingeschreven := true, geregistreerdeOnderneming := false,
        geenIngeschrevenBestuurdersEnGeenOpgaveSinds := some (Datum.nr ⟨2025, 9, 10⟩),
        rechtspersoonOnbereikbaarZonderAdreswijziging := true }
    g.magBeschikken k true true none (Datum.nr ⟨2026, 11, 13⟩) = false ∧
    g.magBeschikken k true true (some pub) (Datum.nr ⟨2026, 11, 6⟩) = false ∧
    g.magBeschikken k true true (some pub) (Datum.nr ⟨2026, 11, 13⟩) = true := by decide +kernel

/-- Bij vernietiging van de ontbinding door de Kamer blijft bij herleving de
termijn van art. 3:320 behouden voor de periode waarin de rechtspersoon niet bestond. -/
theorem art2_19a_beroepEnVerjaring (ophouden herleven einde : Dag) (h : ophouden ≤ einde)
    (ht : einde ≤ Kalender.maandenLater herleven 6) :
    ((art2_19a_beroep true true true (some ophouden) (some herleven)).2.bind (·.verleng einde)) =
      some (Kalender.maandenLater herleven 6) := by
  simpa [art2_19a_beroep] using art2_23c_verlengd ophouden herleven einde h ht

/-- De ontbrekende oudere jaarrekening hoort bij beëindiging zonder baten bij
de deponering na afloop van de twaalf maanden. Bij de controleplicht uit art. 2:393
wordt ook de ontbrekende verklaring toegevoegd. -/
theorem art2_19b_verstrekenJaar :
    let eind := Datum.nr ⟨2024, 12, 31⟩
    let ontbonden := Datum.nr ⟨2026, 1, 1⟩
    art2_19b_oudBoekjaar 2024 eind ontbonden false {} .beslotenVennootschap .groot =
      [.oudeJaarrekening 2024, .oudeAccountantsverklaring 2024] ∧
    art2_19b_oudBoekjaar 2024 eind ontbonden true {} .beslotenVennootschap .groot = [] ∧
    art2_19b_oudBoekjaar 2024 eind ontbonden false {} .beslotenVennootschap .klein =
      [.oudeJaarrekening 2024] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
