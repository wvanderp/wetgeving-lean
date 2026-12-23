import Rechtspraak.RaadVanState.ConsulaireBijstandGazaRvS2026.Weigering
import Rechtspraak.RechtbankDenHaag.ConsulaireBijstandGazaRb2026.Kader

/-!
# Rb. Den Haag 27 november 2026: het gebod wordt afgewezen

Bron: [ECLI:NL:RBDHA:2026:35124](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:35124), vordering I
voor "de eisers in Gaza", onder wie eiser sub 138 (mvv voor medische behandeling) en zijn gezin (sub 139–141).
-/

namespace Rechtspraak.ConsulaireBijstandGazaRb2026

open Wetgeving

/-- Wat de voorzieningenrechter over vordering I vaststelt. Hij noemt de mensenrechtenschendingen "gesteld"
(rov. 5.12) en weegt geen belangen af; die punten blijven dus open. -/
@[overweging "5.3", overweging "5.4", overweging "5.6", overweging "5.9", overweging "5.11", overweging "5.12"]
def vaststellingen : Vaststellingen where
  spoedeisend := some true                       -- 5.3
  rechtsmacht := some false                      -- 5.9, niet betwist
  wettelijkeAanspraak := some false              -- 5.4 en 5.6
  lezing := some .eerstVerantwoordelijkheid      -- 5.12
  verantwoordelijk := some false                 -- 5.11

/-- De motivering draagt de afwijzing: zij volgt, wat er ook op de open punten had gestaan. -/
theorem afwijzing_gedragen : draagkracht vaststellingen.aanvullingen (fun o => !gebod o) = .draagt := by
  decide

/-- De afwijzing steunt dus niet op een afweging van belangen: ook als de weigering onevenredig was, had de
uitkomst bij deze vaststellingen niet anders kunnen zijn. -/
theorem afwijzing_zonderAfweging (o : Oordelen) (h : vaststellingen.strookt o) : gebod o = false := by
  have := draagkracht_draagt afwijzing_gedragen o (vaststellingen.volledig o h)
  simpa using this

/-- Rov. 5.19 (vordering II): tegen het niet tijdig beslissen op een nieuwe mvv-aanvraag staat beroep bij de
bestuursrechter open (art. 6:2 en 8:1 Awb). Daarom zijn de eisers daarin niet-ontvankelijk. -/
theorem vorderingII_naarBestuursrechter (belanghebbende : Prop) (h : belanghebbende) :
    Awb.art8_1_beroepMogelijk belanghebbende .nietTijdigBesluit := ⟨h, .inl trivial⟩

end Rechtspraak.ConsulaireBijstandGazaRb2026
