import ApvNissewaard.Basis.Tijd
import ApvNissewaard.H1.Definities
import ApvNissewaard.H3.Begrippen

/-! # APV 3:12–3:22 — Uitoefening en overige bepalingen -/

namespace Apv.H3

open Apv

/-- 3:12 lid 1. Een vergunning kan een ruimer of beperkter sluitingsrooster vastleggen. -/
def art3_12_gesloten (tijd : Moment) (vergunningSluitingsrooster : Option (Moment → Bool)) :
    Bool :=
  match vergunningSluitingsrooster with
  | some rooster => rooster tijd
  | none => decide (tussen (hm 1 0) (hm 10 0) tijd.minuut)

def art3_12_lid1_overtreding (gesloten openVoorBezoekers laatBezoekerToe laatBezoekerVerblijven :
    Bool) : Bool :=
  gesloten && (openVoorBezoekers || laatBezoekerToe || laatBezoekerVerblijven)

def art3_12_lid2_overtreding (gesloten bezoekerAanwezig : Bool) : Bool :=
  gesloten && bezoekerAanwezig

def art3_12_lid3_overtreding (leeftijd : Nat) (laatToe laatVerblijven : Bool) : Bool :=
  decide (leeftijd < 18) && (laatToe || laatVerblijven)

example : art3_12_gesloten ⟨.maandag, hm 1 0, by decide⟩ none = true := by decide
example : art3_12_gesloten ⟨.maandag, hm 10 0, by decide⟩ none = false := by decide

structure art3_13_Advertentie where
  telefoonnummers : List Nat
  vergunningnummer : Option Nat
  bedrijfsnaamVermeld : Bool
  biedtOnveiligeSeksAan : Bool
  garandeertSoaVrij : Bool

def art3_13_a_overtreding (ad : art3_13_Advertentie) (telefoon nummer : Nat) : Bool :=
  !(ad.telefoonnummers.contains telefoon && ad.vergunningnummer == some nummer &&
    ad.bedrijfsnaamVermeld)

def art3_13_b_overtreding (ad : art3_13_Advertentie) (telefoon : Nat) : Bool :=
  ad.telefoonnummers.any (· != telefoon)

example :
    let advertentie : art3_13_Advertentie := ⟨[10, 11], some 1, true, false, false⟩
    art3_13_a_overtreding advertentie 10 1 = false ∧
      art3_13_b_overtreding advertentie 10 = true := by decide

def art3_13_c_overtreding (ad : art3_13_Advertentie) (a : Activiteit) : Bool :=
  decide (art3_2_prostitutiebedrijf a) && (ad.biedtOnveiligeSeksAan || ad.garandeertSoaVrij)

def art3_14_lid1_overtreding (laatProstitueeWerken : Bool) (leeftijd : Nat)
    (verblijfOfWerkInNederlandInStrijdVreemdelingenwet : Bool) : Bool :=
  laatProstitueeWerken && (decide (leeftijd < 21) || verblijfOfWerkInNederlandInStrijdVreemdelingenwet)

def art3_14_lid2_overtreding (werktAlsProstitueeVoorOfBijExploitant
    exploitantHeeftProstitutiebedrijfsvergunning : Bool) : Bool :=
  werktAlsProstitueeVoorOfBijExploitant && !exploitantHeeftProstitutiebedrijfsvergunning

/-- 3:15 lid 1 a–d. De waarden betreffen de beschrijving van maatregelen in het bedrijfsplan. -/
structure art3_15_Maatregelen where
  hygiëne : Bool
  gezondheidVeiligheidZelfbeschikkingProstituee : Bool
  gezondheidKlanten : Bool
  voorkomenStrafbareFeiten : Bool

def art3_15_lid1_voldoet (m : art3_15_Maatregelen) : Bool :=
  m.hygiëne && m.gezondheidVeiligheidZelfbeschikkingProstituee && m.gezondheidKlanten &&
    m.voorkomenStrafbareFeiten

/-- 3:15 lid 2 a–o, in bronvolgorde. Elk veld betreft de waarborg van de maatregelen uit lid 1
onder a en b. Bij een bedrijf zonder werkruimte worden locatiegebonden eisen naar toepasselijkheid
beoordeeld. -/
structure art3_15_Waarborgen where
  hygiëneVolgensBrancheEnControleerbaar : Bool
  gezondeVeiligeWerkmaatregelenInzichtelijkEnControleerbaar : Bool
  steedsVoldoendeCondoomsMetCEMarkering : Bool
  goedWerkendAlarmInWerkruimte : Bool
  regelmatigSoaOnderzoekMogelijkEnInformatieVoldoende : Bool
  geenGedwongenGeneeskundigOnderzoek : Bool
  vrijeArtsenkeuze : Bool
  klantenEnDienstenWeigerenZonderGevolgen : Bool
  alcoholEnDrugsWeigerenZonderGevolgen : Bool
  professioneleEisenAgressiebeheersingEnBHVEnScholingWaarNodig : Bool
  voorafZelfredzaamheidBeoordeeldAanEigenPlaneisen : Bool
  verhuurOfArbeidsvoorwaardenPerProstitueeAantoonbaar : Bool
  regelmatigeDwangcontroleEnInformatieHulpverlening : Bool
  informatieOverHulpBijStoppen : Bool
  beperkingOverlastOmgeving : Bool

def art3_15_lid2_voldoet (w : art3_15_Waarborgen) : Bool :=
  w.hygiëneVolgensBrancheEnControleerbaar &&
  w.gezondeVeiligeWerkmaatregelenInzichtelijkEnControleerbaar &&
  w.steedsVoldoendeCondoomsMetCEMarkering && w.goedWerkendAlarmInWerkruimte &&
  w.regelmatigSoaOnderzoekMogelijkEnInformatieVoldoende && w.geenGedwongenGeneeskundigOnderzoek &&
  w.vrijeArtsenkeuze && w.klantenEnDienstenWeigerenZonderGevolgen &&
  w.alcoholEnDrugsWeigerenZonderGevolgen &&
  w.professioneleEisenAgressiebeheersingEnBHVEnScholingWaarNodig &&
  w.voorafZelfredzaamheidBeoordeeldAanEigenPlaneisen &&
  w.verhuurOfArbeidsvoorwaardenPerProstitueeAantoonbaar &&
  w.regelmatigeDwangcontroleEnInformatieHulpverlening && w.informatieOverHulpBijStoppen &&
  w.beperkingOverlastOmgeving

structure art3_15_Bedrijfsplan where
  maatregelen : art3_15_Maatregelen
  waarborgen : art3_15_Waarborgen

def art3_15_planVoldoet (plan : Option art3_15_Bedrijfsplan) : Bool :=
  plan.any fun p => art3_15_lid1_voldoet p.maatregelen && art3_15_lid2_voldoet p.waarborgen

def art3_15_lid3_nageleefd (prostitutiebedrijf planBijAanvraagBeschikbaar : Bool) : Bool :=
  !prostitutiebedrijf || planBijAanvraagBeschikbaar

def art3_15_lid4_meldingNageleefd (wijzigingVoorgenomen onverwijldAanBevoegdOrgaanGemeld : Bool) :
    Bool :=
  !wijzigingVoorgenomen || onverwijldAanBevoegdOrgaanGemeld

def art3_15_lid4_wijzigingOnderdeel (gewijzigdPlan : art3_15_Bedrijfsplan)
    (doorBevoegdOrgaanGoedgekeurd : Bool) : Bool :=
  doorBevoegdOrgaanGoedgekeurd && art3_15_planVoldoet (some gewijzigdPlan)

def art3_15_lid5_nageleefd (werkzameProstituee rechtenOpSchrift
    uitgereiktInBegrijpelijkeTaal : Bool) : Bool :=
  !werkzameProstituee || (rechtenOpSchrift && uitgereiktInBegrijpelijkeTaal)

def art3_15_lid6_nageleefd (seksinrichting zichtbaarVoorKlant
    alleWeigeringsrechtenVermeld : Bool) (aantalVerschillendeTalen : Nat) : Bool :=
  !seksinrichting ||
    (zichtbaarVoorKlant && alleWeigeringsrechtenVermeld && decide (2 ≤ aantalVerschillendeTalen))

def art3_17_lid1_overtreding (daadwerkelijkUitgeoefend exploitantAanwezig beheerderAanwezig :
    Bool) : Bool :=
  daadwerkelijkUitgeoefend && !(exploitantAanwezig || beheerderAanwezig)

structure art3_17_Administratie where
  deugdelijk : Bool
  actueleWerkzameProstituees : Bool
  actueleVerhuur : Bool
  actueleZelfredzaamheidsdocumentatiePerProstituee : Bool
  actueleBeheerdersroosters : Bool

def art3_17_lid2_b_nageleefd (a : art3_17_Administratie) : Bool :=
  a.deugdelijk && a.actueleWerkzameProstituees && a.actueleVerhuur &&
    a.actueleZelfredzaamheidsdocumentatiePerProstituee && a.actueleBeheerdersroosters

def art3_17_lid2_c_nageleefd (bewaardVolgensWettelijkeTermijnen steedsBeschikbaarVoorToezicht :
    Bool) : Bool :=
  bewaardVolgensWettelijkeTermijnen && steedsBeschikbaarVoorToezicht

def art3_17_lid2_d_nageleefd (seksinrichting medewerkerGGDOfAangewezenInstelling
    voorlichtingPreventieOfVerspreiding toegelaten : Bool) : Bool :=
  !(seksinrichting && medewerkerGGDOfAangewezenInstelling && voorlichtingPreventieOfVerspreiding)
    || toegelaten

def art3_17_lid2_e_nageleefd (signaalMensenhandelDwangOfUitbuiting onverwijldBijPolitieGemeld :
    Bool) : Bool :=
  !signaalMensenhandelDwangOfUitbuiting || onverwijldBijPolitieGemeld

def art3_17_lid2_f_nageleefd (voorgenomenNietGebruikTenMinsteEenMaand
    onverwijldAanBevoegdOrgaanGemeld redenVermeld verwachteDuurVermeld : Bool) : Bool :=
  !voorgenomenNietGebruikTenMinsteEenMaand ||
    (onverwijldAanBevoegdOrgaanGemeld && redenVermeld && verwachteDuurVermeld)

/-- Zorgplichten 3:17 lid 2 a–g. Voor d–f geldt de toets per bezoek, signaal of periode. -/
def art3_17_lid2_nageleefd (eigenWerktijdenRedelijkerwijsMogelijk : Bool)
    (administratie : art3_17_Administratie)
    (bewaringEnToegangToezicht toegangGezondheidsmedewerkers meldingenPolitie
      meldingenNietGebruik nodigeVoorGoedeGangVanZaken : Bool) : Bool :=
  eigenWerktijdenRedelijkerwijsMogelijk && art3_17_lid2_b_nageleefd administratie &&
    bewaringEnToegangToezicht && toegangGezondheidsmedewerkers && meldingenPolitie &&
    meldingenNietGebruik && nodigeVoorGoedeGangVanZaken

def art3_18_a_overtreding (prostituee vanuitGebouwOfToegang steltZichBeschikbaar : Bool)
    (plaatsVanKlanten : H1.Plaats) : Bool :=
  prostituee && vanuitGebouwOfToegang && steltZichBeschikbaar &&
    decide (H1.art1_1_openbarePlaats plaatsVanKlanten)

def art3_18_b_overtreding (prostituee bejegentHinderlijk dringtZichOp
    vrijwelOfGeheelOngekleed achterRaamOfInToegangSeksinrichting : Bool) : Bool :=
  prostituee && (bejegentHinderlijk || dringtZichOp ||
    (vrijwelOfGeheelOngekleed && achterRaamOfInToegangSeksinrichting))

/-- De plaats is de openbare plaats waarop of waaraan men zich bevindt of vanwaar men zichtbaar is. -/
def art3_19_overtreding (plaats : H1.Plaats)
    (opOfAanPlaats zichtbaarVanafPlaats vergundeSeksinrichting houdtZichOpMetKennelijkDoel
      ontuchtKennelijkInKaderVanProstitutie : Bool) : Bool :=
  decide (H1.art1_1_openbarePlaats plaats) &&
    (((opOfAanPlaats || zichtbaarVanafPlaats) && !vergundeSeksinrichting &&
      houdtZichOpMetKennelijkDoel) || (opOfAanPlaats && ontuchtKennelijkInKaderVanProstitutie))

def art3_20_magVerwijderingsbevelGeven (politieambtenaar toezichthouder
    metOogOpNalevingArt3_19 onmiddellijkInBepaaldeRichting : Bool) : Bool :=
  (politieambtenaar || toezichthouder) && metOogOpNalevingArt3_19 &&
    onmiddellijkInBepaaldeRichting

def art3_21_lid1_overtreding (klant seksueleHandelingenMetProstituee werkVoorOfBijOnvergundeExploitant
    weetOfMoetRedelijkerwijsVermoeden : Bool) : Bool :=
  klant && seksueleHandelingenMetProstituee && werkVoorOfBijOnvergundeExploitant &&
    weetOfMoetRedelijkerwijsVermoeden

/-- 3:21 leden 2 en 3. De uitzondering geldt uitsluitend voor het locatieverbod. -/
def art3_21_lid2_overtreding (plaats : H1.Plaats)
    (opOfAanPlaats inAnderePubliekToegankelijkePlaats vergundeSeksinrichting
      gebruiktDienstenProstituee : Bool) : Bool :=
  gebruiktDienstenProstituee && !vergundeSeksinrichting &&
    ((opOfAanPlaats && decide (H1.art1_1_openbarePlaats plaats)) || inAnderePubliekToegankelijkePlaats)

inductive art3_22_Handeling where
  | tentoonstellen | aanbieden | aanbrengen

/-- Leden 1 en 2. De bekendmaking betreft deze rechthebbende en wijze van handelen.
Lid 2 zondert uit wat dient "tot het openbaren van gedachten en gevoelens, bedoeld in artikel 7,
eerste lid, van de Grondwet": een uiting door de drukpers die geen handelsreclame is
(`Wetgeving.Grondwet.art7_lid1_drukpers`). De kwalificatie van het materiaal als uiting is
invoer. -/
def art3_22_overtreding {Persoon Zaak : Type} (zeggenschap : List (H1.Zeggenschap Persoon Zaak))
    (persoon : Persoon) (onroerendeZaak : Zaak) (_handeling : art3_22_Handeling)
    (inOfOpZaak openlijk erotischPornografischMateriaal burgemeesterMaakteGevaarBekend : Bool)
    (uiting : Wetgeving.Grondwet.Art7_Uiting) : Prop :=
  H1.art1_1_rechthebbende zeggenschap persoon onroerendeZaak ∧ inOfOpZaak = true ∧
    openlijk = true ∧ erotischPornografischMateriaal = true ∧
    burgemeesterMaakteGevaarBekend = true ∧ Wetgeving.Grondwet.art7_lid1_drukpers uiting = false

/-- 3:22 lid 2: drukwerk dat gedachten of gevoelens openbaart, valt nooit onder het verbod. -/
theorem art3_22_lid2_drukpers {Persoon Zaak : Type} (zs : List (H1.Zeggenschap Persoon Zaak))
    (p : Persoon) (z : Zaak) (h : art3_22_Handeling) (a b c d : Bool) :
    ¬ art3_22_overtreding zs p z h a b c d { middel := .drukpers } := by
  intro ⟨_, _, _, _, _, hu⟩
  exact absurd hu (by decide)

/-- 3:22 lid 2 volgt art. 7 lid 4 Grondwet: erotische handelsreclame in drukwerk is niet
uitgezonderd. -/
example : Wetgeving.Grondwet.art7_lid1_drukpers
    { middel := .drukpers, handelsreclame := true } = false := rfl

end Apv.H3
