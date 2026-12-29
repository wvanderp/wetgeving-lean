import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Kieswet.HE.Stembureaus
import Wetgeving.Rijk.Kieswet.HB.Kiesrecht
import Wetgeving.Rijk.Kieswet.HV.Opvolging
import Wetgeving.Rijk.Grondwet.H03.Werkwijze
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Het kiesrecht van de Kieswet binnen de Grondwet

De Grondwet zegt wie mag kiezen (art. 54, 55, 129, 130 en 132a), de Kieswet werkt dat uit (art. B 1, B 2, B 3, Pa 2, Ya 14 en Ya 22). Hier staat één
persoon centraal: `Persoon.alsKiezer` leest dezelfde feiten met de ogen van de Grondwet. De stellingen bewijzen dat beide wetten dan tot
dezelfde uitkomst komen.

Eén voorwaarde loopt overal mee: de strafrechter mocht de ontzetting uitspreken (art. 28 Wetboek van Strafrecht). Waarom die nodig is, laat
`art_B5_volgtDeRechter` zien.
-/

namespace Wetgeving.Kieswet

open WetboekVanStrafrecht (Ontzettingsvonnis maand)

/-- Een ontzetting als veroordeling in de zin van art. 54 lid 2 Grondwet, naar de toestand op `dag`. Levenslang telt als ten minste een
jaar; een ontzetting waarvan de duur voorbij is, telt niet meer. -/
def alsVeroordeling (dag : Datum) (v : Ontzettingsvonnis) : Grondwet.Veroordeling where
  delictAangewezenBij := if v.ontzetting.bijDeWetGenoemd then .wet else .geen
  onherroepelijk := v.onherroepelijkOp.any (decide <| · ≤ dag.nr)
  vrijheidsstrafMaanden := v.ontzetting.gevangenisstraf.elim 12 (· / maand 1)
  ontzetVanKiesrecht := v.ontzetting.recht == .kiesrecht && v.geldtOp dag.nr

/-- Dezelfde persoon voor de Grondwet. De wettelijke uitzondering voor Nederlanders buiten Nederland is die van art. B 1. -/
def Persoon.alsKiezer {G : Type} (p : Persoon G) (dag : Datum) : Grondwet.Kiezer where
  nederlander := p.nederlander
  geboren := p.geboren
  ingezetene := p.woonplaats.inNederland
  wettelijkeUitzondering := art_B1_lid2_uitgezonderd p
  veroordelingen := p.ontzettingen.map (alsVeroordeling dag)

/-- De strafrechter mocht elke ontzetting van deze persoon uitspreken (art. 28 en 29 Wetboek van Strafrecht). -/
def Persoon.ontzettingenMogelijk {G : Type} (p : Persoon G) : Prop := ∀ v ∈ p.ontzettingen, v.ontzetting.mogelijk = true

/-- Eén ontzetting: art. 28 lid 3 Wetboek van Strafrecht vraagt precies wat art. 54 lid 2 Grondwet eist: een misdrijf dat de wet noemt en
ten minste een jaar gevangenisstraf. -/
theorem alsVeroordeling_uitgesloten (dag : Datum) (v : Ontzettingsvonnis) (h : v.ontzetting.mogelijk = true) :
    Grondwet.art54_lid2_uitgesloten (alsVeroordeling dag v) = (v.ontzetting.recht == .kiesrecht && v.geldtOp dag.nr) := by
  obtain ⟨⟨r, bij, amb, straf, ben, bijz⟩, onh, uitv, duur⟩ := v
  cases hk : (r == .kiesrecht && Ontzettingsvonnis.geldtOp ⟨⟨r, bij, amb, straf, ben, bijz⟩, onh, uitv, duur⟩ dag.nr) with
  | false => simp [Grondwet.art54_lid2_uitgesloten, alsVeroordeling, hk]
  | true =>
    have hk' := hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk'
    obtain ⟨hr, hg⟩ := hk'
    subst hr
    have hb : bij = true := by simp [WetboekVanStrafrecht.Ontzetting.mogelijk] at h; exact h.1
    have ho : onh.any (decide <| · ≤ dag.nr) = true := by
      cases onh with
      | none => simp [Ontzettingsvonnis.geldtOp, Ontzettingsvonnis.ingang] at hg
      | some o =>
        simp [Ontzettingsvonnis.geldtOp, Ontzettingsvonnis.ingang, WetboekVanStrafrecht.art31_lid2_ingang] at hg
        simpa using hg.1
    have hs : 12 ≤ straf.elim 12 (· / maand 1) := by
      cases straf with
      | none => simp
      | some d =>
        simp [WetboekVanStrafrecht.Ontzetting.mogelijk, WetboekVanStrafrecht.jaar, maand] at h ⊢
        omega
    subst hb
    simp [Grondwet.art54_lid2_uitgesloten, alsVeroordeling, hg, ho, hs, Grondwet.bijDeWet]

/-- **Art. B 5 sluit dezelfde mensen uit als art. 54 lid 2 Grondwet**, zolang de strafrechter zich aan art. 28 Wetboek van Strafrecht
hield. -/
theorem art_B5_grondwet54 {G : Type} (p : Persoon G) (dag : Datum) (h : p.ontzettingenMogelijk) :
    (p.alsKiezer dag).uitgesloten = p.ontzet dag := by
  simp only [Grondwet.Kiezer.uitgesloten, Persoon.alsKiezer, Persoon.ontzet, ontzetVanKiesrecht, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp]
  constructor
  · rintro ⟨v, hv, hx⟩; exact ⟨v, hv, by rw [← alsVeroordeling_uitgesloten dag v (h v hv)]; exact hx⟩
  · rintro ⟨v, hv, hx⟩; exact ⟨v, hv, by rw [alsVeroordeling_uitgesloten dag v (h v hv)]; exact hx⟩

/-- **Art. B 5 toetst zelf niet of de ontzetting mocht.** Ontzet een onherroepelijk vonnis iemand van het kiesrecht bij zes maanden
gevangenisstraf, in strijd met art. 28 lid 3 Wetboek van Strafrecht, dan sluit art. B 5 hem uit en art. 54 lid 2 Grondwet niet. De grens
van een jaar uit de Grondwet hangt dus geheel aan het Wetboek van Strafrecht. -/
theorem art_B5_volgtDeRechter :
    let v : Ontzettingsvonnis :=
      { ontzetting := { recht := .kiesrecht, bijDeWetGenoemd := true, gevangenisstraf := some (maand 6) }
        onherroepelijkOp := some (Datum.nr ⟨2021, 6, 1⟩), duur := some (maand 36) }
    v.ontzetting.mogelijk = false ∧ ontzetVanKiesrecht [v] ⟨2022, 1, 31⟩ = true ∧
      Grondwet.art54_lid2_uitgesloten (alsVeroordeling ⟨2022, 1, 31⟩ v) = false := by decide

/-- Wie in Aruba, Curaçao of Sint Maarten onder de uitzondering van art. B 1 valt, is geen ingezetene. Alleen voor zulke Nederlanders
staat art. 54 lid 1 Grondwet een uitzondering toe. -/
theorem art_B1_uitzondering {G : Type} (p : Persoon G) (h : art_B1_lid2_uitgezonderd p = true) : p.woonplaats.inNederland = false := by
  unfold art_B1_lid2_uitgezonderd at h
  cases hw : p.woonplaats <;> simp_all [Woonplaats.inNederland]

/-- **Tweede Kamer.** Art. B 1 geeft het kiesrecht aan precies dezelfde mensen als art. 54 Grondwet. -/
theorem art_B1_grondwet54 {G : Type} (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk) :
    art_B1_kiesgerechtigd p d = Grondwet.art54_kiesgerechtigd (p.alsKiezer d.kandidaatstelling) d.stemming := by
  have hu := art_B5_grondwet54 p d.kandidaatstelling h
  have hw := art_B1_uitzondering p
  simp only [art_B1_kiesgerechtigd, Grondwet.art54_kiesgerechtigd, hu, Persoon.achttien]
  simp only [Persoon.alsKiezer]
  cases he : art_B1_lid2_uitgezonderd p <;> simp_all

/-- **Kiescollege voor niet-ingezetenen.** Art. Pa 2 volgt art. 55 lid 2 Grondwet. -/
theorem art_Pa2_grondwet55 {G : Type} (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk) :
    art_Pa2_kiesgerechtigd p d = Grondwet.art55_lid2_kiesgerechtigd (p.alsKiezer d.kandidaatstelling) d.stemming := by
  rw [Grondwet.art55_lid2_kiesgerechtigd, ← art_B1_grondwet54 p d h]
  simp only [art_Pa2_kiesgerechtigd, art_B1_kiesgerechtigd, Persoon.alsKiezer]
  cases p.nederlander <;> cases p.achttien d <;> cases p.woonplaats.inNederland <;> simp

/-- Wie in een van deze gemeenten woont, is ingezetene van Nederland en valt niet onder de uitzondering van art. B 1. -/
theorem woontIn_ingezetene {G : Type} (p : Persoon G) (gebied : G → Bool) (h : p.woontIn gebied = true) :
    p.woonplaats.inNederland = true ∧ art_B1_lid2_uitgezonderd p = false := by
  unfold Persoon.woontIn at h
  cases hw : p.woonplaats <;> simp_all [Woonplaats.inNederland, art_B1_lid2_uitgezonderd]

/-- **Provinciale staten.** Art. B 2 volgt art. 129 lid 1 Grondwet: ingezetene van de provincie en verder de eisen voor de Tweede
Kamer. -/
theorem art_B2_grondwet129 {G : Type} (provincie : G → Bool) (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk) :
    art_B2_kiesgerechtigd provincie p d =
      Grondwet.art129_lid1_kiesgerechtigd (p.alsKiezer d.kandidaatstelling) (p.woontIn provincie) d.stemming := by
  rw [Grondwet.art129_lid1_kiesgerechtigd, ← art_B1_grondwet54 p d h]
  cases hw : p.woontIn provincie with
  | false => simp [art_B2_kiesgerechtigd, hw]
  | true => simp [art_B2_kiesgerechtigd, art_B1_kiesgerechtigd, hw, (woontIn_ingezetene p provincie hw).2]

/-- **Gemeenteraad.** Wie volgens art. B 3 voor de raad mag kiezen, voldoet aan de grens van art. 130 Grondwet: ook een niet-Nederlander
haalt de eisen voor Nederlanders. Omgekeerd niet: art. B 3 vraagt van hem meer. -/
theorem art_B3_grondwet130 {G : Type} (gemeente : G → Bool) (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk)
    (hk : art_B3_kiesgerechtigd gemeente p d = true) :
    Grondwet.art130_toekenningToegestaan .gemeenteraad .wet (p.alsKiezer d.kandidaatstelling) (p.woontIn gemeente) d.stemming = true := by
  simp only [art_B3_kiesgerechtigd, Bool.and_eq_true, Bool.not_eq_true', Persoon.achttien] at hk
  have hu := art_B5_grondwet54 p d.kandidaatstelling h
  simp only [Grondwet.Kiezer.uitgesloten] at hu
  have hw := woontIn_ingezetene p gemeente hk.1.1.1.1
  simp [Grondwet.art130_toekenningToegestaan, Grondwet.art130_nietNederlanderMogelijk, Grondwet.bijDeWet,
    Grondwet.art129_lid1_kiesgerechtigd, Grondwet.art54_kiesgerechtigd, Grondwet.Kiezer.uitgesloten, hu, hk.2, hk.1.1.1.1]
  simp [Persoon.alsKiezer, hk.1.1.1.2, hw.1]

/-! ## Caribisch Nederland -/

/-- Wie op Bonaire, Sint Eustatius of Saba woont, is ingezetene van Nederland en valt niet onder de uitzondering van art. B 1. -/
theorem woontInLichaam_ingezetene {G : Type} (p : Persoon G) (lichaam : G → Bool) (h : p.woontInLichaam lichaam = true) :
    p.woonplaats.inNederland = true ∧ art_B1_lid2_uitgezonderd p = false := by
  unfold Persoon.woontInLichaam at h
  cases hw : p.woonplaats <;> simp_all [Woonplaats.inNederland, art_B1_lid2_uitgezonderd]

/-- **Kiescollege in Caribisch Nederland.** Art. Ya 22 wijst dezelfde mensen aan als art. 132a lid 3 Grondwet. -/
theorem art_Ya22_grondwet132a {G : Type} (lichaam : G → Bool) (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk) :
    art_Ya22_kiesgerechtigd lichaam p d =
      Grondwet.art132a_lid3_kiescollege (p.alsKiezer d.kandidaatstelling) (p.woontInLichaam lichaam) d.stemming := by
  rw [Grondwet.art132a_lid3_kiescollege, Grondwet.art129_lid1_kiesgerechtigd, ← art_B1_grondwet54 p d h]
  cases hw : p.woontInLichaam lichaam with
  | false => simp [art_Ya22_kiesgerechtigd, hw]
  | true => simp [art_Ya22_kiesgerechtigd, art_B1_kiesgerechtigd, hw, (woontInLichaam_ingezetene p lichaam hw).2]

/-- **Eilandsraad.** Wie volgens art. Ya 14 mag kiezen, blijft binnen art. 130 en 132a lid 2 Grondwet, ook zonder Nederlandse
nationaliteit. -/
theorem art_Ya14_grondwet130 {G : Type} (lichaam : G → Bool) (p : Persoon G) (d : Peildagen) (h : p.ontzettingenMogelijk)
    (hk : art_Ya14_kiesgerechtigd lichaam p d = true) :
    Grondwet.art130_toekenningToegestaan .eilandsraad .wet (p.alsKiezer d.kandidaatstelling) (p.woontInLichaam lichaam) d.stemming = true := by
  simp only [art_Ya14_kiesgerechtigd, Bool.and_eq_true, Bool.not_eq_true', Persoon.achttien] at hk
  have hu := art_B5_grondwet54 p d.kandidaatstelling h
  simp only [Grondwet.Kiezer.uitgesloten] at hu
  have hw := woontInLichaam_ingezetene p lichaam hk.1.1.1.1
  simp [Grondwet.art130_toekenningToegestaan, Grondwet.art130_nietNederlanderMogelijk, Grondwet.bijDeWet,
    Grondwet.art129_lid1_kiesgerechtigd, Grondwet.art54_kiesgerechtigd, Grondwet.Kiezer.uitgesloten, hu, hk.2, hk.1.1.1.1]
  simp [Persoon.alsKiezer, hk.1.1.1.2, hw.1]

/-- **De nieuwe Kamer treedt aan zodra zij zou kunnen vergaderen.** Art. V 15 vraagt van de goedgekeurde geloofsbrieven precies wat art. 67 Grondwet van de aanwezigen vraagt: meer dan de helft. Bij 150 leden zijn dat er 76. -/
theorem art_V15_alsQuorum (goedgekeurd aantal v t : Nat) : art_V15_nieuweRaadTreedtAan goedgekeurd aantal = Grondwet.art67_lid1_quorum ⟨aantal, goedgekeurd, v, t⟩ ∧ art_V15_nieuweRaadTreedtAan 75 150 = false ∧ art_V15_nieuweRaadTreedtAan 76 150 = true := ⟨rfl, by decide, by decide⟩

/-- Wie op vrijdag 19 maart 2027 benoemd wordt verklaard, krijgt uiterlijk maandag 22 maart bericht: het weekend telt niet. -/
theorem art_V1_overWeekend : art_V1_lid1_kennisgeving (Datum.nr ⟨2027, 3, 19⟩) = Datum.nr ⟨2027, 3, 22⟩ ∧ art_V1_lid1_kennisgeving (Datum.nr ⟨2027, 3, 16⟩) = Datum.nr ⟨2027, 3, 17⟩ := by decide +kernel

/-- **Hoe groot een gewoon stembureau is, staat niet in de Kieswet.** Art. E 3 lid 3 laat dat aan een algemene maatregel van bestuur. Art. 59 Grondwet staat dat toe zolang "bij de wet geregeld" ook delegatie
dekt; in de letterlijke lezing niet. Voor het centraal stembureau van een gemeente noemt de wet de aantallen wel zelf. -/
theorem art_E3_grondwet59 (o : Vertegenwoordiging) : Bureau.stembureau.aantallen o = none ∧ Grondwet.art59_kiesrecht.term.toegestaan .krachtensWet = true ∧
    Grondwet.art59_kiesrecht.term.toegestaanLetterlijk .krachtensWet = false ∧ Bureau.centraal.aantallen .gemeenteraad = some [3, 5] := ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.Kieswet
