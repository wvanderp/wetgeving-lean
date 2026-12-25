import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Parkeren
import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen

/-!
# Hoofdstuk 5, afdeling 1 — Weesvoertuigen (art. 5:5a)

Brontekst: `bron/tekst/H5.md`. Het artikel geldt sinds 19 december 2026 (Gemeenteblad 2026, 584217).

Lid 3 laat de andere artikelen van de afdeling voorgaan. **Interpretatie:** een ander artikel "voorziet" als zijn
verbod op het voertuig van toepassing is, ook als het college daarvan ontheffing gaf: dan is het onderwerp daar
geregeld. In een strengere lezing gaat 5:5a alleen opzij voor een werkelijke overtreding, en moet een vergund
voertuig na negentig dagen alsnog weg.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-- Een ander artikel van de afdeling over parkeren op de weg, met de feiten van dat artikel. Art. 5:10 en 5:11
gaan niet over de rijbaan of juist niet over de weg; ook 5:10 kan een weggedeelte betreffen. -/
@[artikel "5:5a" 3]
inductive Art5_5a_AnderArtikel where
  | art5_2 (p : Art5_2_Persoon) (vs : List Art5_2_Voertuig) (wegAlsWerkplaats : Bool)
  | art5_3 (besluiten : List Aanwijzingsbesluit) (s : Art5_3_Situatie)
  | art5_4 (s : Art5_4_Situatie)
  | art5_5 (s : Art5_5_Situatie)
  | art5_6 (besluiten : List Aanwijzingsbesluit) (s : Art5_6_Situatie)
  | art5_7 (s : Art5_7_Situatie)
  | art5_8 (besluiten : List Aanwijzingsbesluit) (s : Art5_8_Situatie)
  | art5_8a (s : Art5_8a_Situatie)
  | art5_9 (s : Art5_9_Situatie)
  | art5_10 (besluiten : List Aanwijzingsbesluit) (s : Art5_10_Situatie)
  | art5_12 (besluiten : List Aanwijzingsbesluit) (s : Art5_12_Situatie)

/-- Het verbod van dat artikel is van toepassing, een ontheffing weggedacht. -/
@[artikel "5:5a" 3]
def Art5_5a_AnderArtikel.voorziet (l : DagenLezing) : Art5_5a_AnderArtikel → Bool
  | .art5_2 p vs w => art5_2_overtreding p vs w false false
  | .art5_3 b s => art5_3_overtreding b { s with ontheffing := false }
  | .art5_4 s => art5_4_overtreding l s
  | .art5_5 s => art5_5_overtreding s
  | .art5_6 b s => art5_6_overtreding l b { s with ontheffingLid1a := false }
  | .art5_7 s => art5_7_overtreding { s with ontheffing := false }
  | .art5_8 b s => art5_8_overtreding l b { s with ontheffingLid1 := false, ontheffingLid2 := false }
  | .art5_8a s => art5_8a_overtreding s
  | .art5_9 s => art5_9_overtreding s
  | .art5_10 b s => art5_10_overtreding b s
  | .art5_12 b s => art5_12_lid1_overtreding b s || art5_12_lid2_overtreding l b s

/-- Feiten bij APV 5:5a. -/
@[artikel "5:5a"]
structure Art5_5a_Situatie where
  stand : Stand
  /-- De periode waarin het voertuig onafgebroken stilstaat. -/
  periode : Periode
  /-- Lid 2: de plek volgens de parkeerbelasting van art. 225 Gemeentewet. -/
  belastingplek : Wetgeving.Gemeentewet.Stilstand := {}
  /-- Lid 2: plaats en tijd zijn voor de parkeerbelasting aangewezen, zodat zij wordt geheven. -/
  geheven : Bool := false
  /-- Lid 2: de belasting is ook betaald. -/
  betaald : Bool := false
  /-- Lid 3: de andere artikelen van de afdeling die op dit voertuig kunnen zien. -/
  andere : List Art5_5a_AnderArtikel := []

/-- APV 5:5a lid 1: een voertuig (1:1) staat langer dan negentig dagen stil op de weg (1:1). Hoe dagen tellen
is een parameter, zoals bij 5:4. "Stil te laten staan" is ruimer dan parkeren, maar na negentig dagen maakt dat
geen verschil. -/
@[artikel "5:5a" 1]
def art5_5a_lid1_verboden (l : DagenLezing) (s : Art5_5a_Situatie) : Bool :=
  decide (H1.art1_1_voertuig s.stand.stilstand.vervoermiddel) && decide (H1.art1_1_weg s.stand.plaats) &&
    langerDanDagen l 90 s.periode

/-- APV 5:5a lid 2: er wordt parkeerbelasting (art. 225 lid 1 Gemeentewet) geheven én betaald. Waar het
voertuig niet mag staan, is er volgens art. 225 lid 2 geen parkeren en dus geen belasting. -/
@[artikel "5:5a" 2]
def art5_5a_lid2_parkeerbelasting (s : Art5_5a_Situatie) : Bool :=
  s.belastingplek.parkeren && s.geheven && s.betaald

/-- APV 5:5a lid 3: een ander artikel van de afdeling voorziet erin. -/
@[artikel "5:5a" 3]
def art5_5a_lid3_voorzien (l : DagenLezing) (s : Art5_5a_Situatie) : Bool :=
  s.andere.any (·.voorziet l)

/-- APV 5:5a. Het artikel kent geen ontheffing. -/
@[artikel "5:5a"]
def art5_5a_overtreding (l : DagenLezing) (s : Art5_5a_Situatie) : Bool :=
  art5_5a_lid1_verboden l s && !art5_5a_lid2_parkeerbelasting s && !art5_5a_lid3_voorzien l s

/-- Een gewone auto die vanaf minuut 0 zo lang op straat staat. -/
def voorbeeldWeesauto (minuten : Nat) : Art5_5a_Situatie :=
  { stand := voorbeeldAutoOpStraat, periode := ⟨0, minuten, Nat.zero_le _⟩ }

/-- Een werkende, schone auto mag precies negentig etmalen blijven staan; een minuut later niet meer. -/
theorem art5_5a_negentigDagen (n : Nat) :
    art5_5a_overtreding .etmalen (voorbeeldWeesauto n) = decide (90 * 24 * 60 < n) := by
  have hv : H1.art1_1_voertuig voorbeeldAutoOpStraat.stilstand.vervoermiddel := by decide
  have hw : H1.art1_1_weg voorbeeldAutoOpStraat.plaats := by decide
  simp [art5_5a_overtreding, art5_5a_lid1_verboden, art5_5a_lid2_parkeerbelasting, art5_5a_lid3_voorzien,
    voorbeeldWeesauto, hv, hw, langerDanDagen, Periode.duur]

/-- Alleen heffen is niet genoeg: wie op een betaalde plek staat zonder te betalen, valt onder 5:5a. Is
stilstaan daar verboden, dan helpt betalen niet (art. 225 lid 2 Gemeentewet). -/
theorem art5_5a_lid2_betalen (l : DagenLezing) :
    let s : Art5_5a_Situatie := { voorbeeldWeesauto (92 * 1440) with geheven := true }
    art5_5a_overtreding l s = true ∧ art5_5a_overtreding l { s with betaald := true } = false ∧
    art5_5a_overtreding l { s with betaald := true, belastingplek := { verboden := true } } = true := by
  cases l <;> decide +kernel

/-- Een defect voertuig dat langer dan negentig dagen geparkeerd staat, overtreedt 5:4, dat al na drie dagen
geldt. 5:5a wijkt dan. Zo is het nieuwe artikel er alleen voor voertuigen die op zich in orde zijn. -/
theorem art5_5a_wijktVoorDefect (l : DagenLezing) (s : Art5_5a_Situatie)
    (h : art5_5a_lid1_verboden l s = true) (hp : s.stand.opDeWegGeparkeerd = true) :
    let d : Art5_4_Situatie := ⟨true, s.stand, s.periode⟩
    art5_4_overtreding l d = true ∧ art5_5a_overtreding l { s with andere := [.art5_4 d] } = false := by
  have hd : art5_4_overtreding l ⟨true, s.stand, s.periode⟩ = true := by
    simp only [art5_5a_lid1_verboden, Bool.and_eq_true] at h
    simp [art5_4_overtreding, hp, langerDanDagen_mono l s.periode (by decide : 3 ≤ 90) h.2]
  exact ⟨hd, by simp [art5_5a_overtreding, art5_5a_lid3_voorzien, Art5_5a_AnderArtikel.voorziet, hd]⟩

/-- Een caravan met een ontheffing van 5:6 mag ook na negentig dagen blijven staan: 5:6 voorziet. In de
strengere lezing van lid 3 zou 5:5a hem alsnog verbieden, zonder dat daarvan ontheffing kan. -/
theorem art5_5a_caravanMetOntheffing (l : DagenLezing) :
    let c := { art5_6_voorbeeldCaravan false with
      periode := ⟨0, 100 * 1440, by decide⟩, ontheffingLid1a := true }
    let s : Art5_5a_Situatie := { stand := c.stand, periode := c.periode, andere := [.art5_6 [] c] }
    art5_6_overtreding l [] c = false ∧ art5_5a_overtreding l s = false ∧
    art5_5a_overtreding l { s with andere := [] } = true := by
  cases l <;> decide +kernel

end Wetgeving.APVNissewaard2020.H5
